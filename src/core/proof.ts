// Direct TS port of the Lav128FS proof layer (fs.go, lanes*.go, plus.go, rounding.go, encoding.go).

import {
  Q0, P, QHat,
  Poly, CRT, Hat, Short,
  hatMul, hatAdd, hatSub, hatReduce, hatB0, hatB, hatRow, shortMul,
  hatReduceCoeff, hatProduct, hatConvert, toCRT, roundToCRT, crtRound, fromCRT,
  crtAdd, crtSub, crtDot, crtDotNTT, crtMul, crtMulNTT, polyMul, polyAdd,
  pNTT, pINTT, hatNTT, hatINTT, canonicalHat, i64, u64,
} from "./ring";
import {
  Prg, ShakeXof, shakeDigest, sampleHat, sampleHatPolys, sampleS1, sampleS2,
  sampleChallenge, samplePhiEta, samplePhiEtaM, rejPhiEta, rejPhiEtaM,
  sampleCRT, gCRT,
} from "./random";

const FS_DOMAIN = "BlinkLabs/LaV/Lav128FS/v1/";
const FS_OUTER = FS_DOMAIN + "outer\0";
const enc = new TextEncoder();
const ascii = (s: string): Uint8Array => enc.encode(s);
const concatBytes = (parts: Uint8Array[]): Uint8Array => {
  let len = 0; for (const p of parts) len += p.length;
  const out = new Uint8Array(len); let off = 0;
  for (const p of parts) { out.set(p, off); off += p.length; }
  return out;
};
const u64Bytes = (x: bigint): Uint8Array => {
  const out = new Uint8Array(8); const y = u64(x);
  for (let i = 0; i < 8; i++) out[i] = Number((y >> BigInt(8 * i)) & 0xffn);
  return out;
};
const u32Bytes = (x: bigint): Uint8Array => {
  const out = new Uint8Array(4); const y = BigInt.asUintN(32, x);
  for (let i = 0; i < 4; i++) out[i] = Number((y >> BigInt(8 * i)) & 0xffn);
  return out;
};
const outerPolyBytes = (poly: bigint[]): Uint8Array => {
  const out = new Uint8Array(256);
  for (let i = 0; i < 32; i++) out.set(u64Bytes(BigInt(poly[i])), 8 * i);
  return out;
};
const innerPolyBytes = (poly: bigint[]): Uint8Array => {
  const out = new Uint8Array(512);
  for (let i = 0; i < 128; i++) out.set(u32Bytes(poly[i]), 4 * i);
  return out;
};
const fsHashParts = (label: string, initial: Uint8Array): Uint8Array[] => [ascii(FS_DOMAIN + label + "\0"), initial];

const fsStatement = (setup: Uint8Array, key: Poly[], value: Poly, msg: Uint8Array): Uint8Array => {
  const parts = fsHashParts("statement", setup);
  for (const p of key) parts.push(outerPolyBytes(p));
  parts.push(outerPolyBytes(value), msg);
  return shakeDigest(parts, 32);
};
const fsCoins = (seed: Uint8Array, statement: Uint8Array): Uint8Array =>
  shakeDigest([...fsHashParts("coins", seed), statement], 32);
const fsInnerStatement = (outer: Uint8Array, z: Poly[], f: Poly): Uint8Array => {
  const parts = fsHashParts("inner", outer);
  for (const p of z) parts.push(outerPolyBytes(p));
  parts.push(outerPolyBytes(f));
  return shakeDigest(parts, 32);
};
const sampleGamma = (out: bigint[], seed: Uint8Array): void => sampleHat(out, new Prg(seed, 1n));
const fsLastRound = (first: Uint8Array, tn: Hat[], h: Hat, v: Hat, vPrime: Hat): Uint8Array => {
  const parts = fsHashParts("round2", first);
  for (const p of [tn[1], tn[2], h, v, vPrime]) parts.push(innerPolyBytes(p));
  return shakeDigest(parts, 32);
};
const fsChallenge = (seed: Uint8Array): Short => {
  const c = new Array(128).fill(0);
  sampleChallenge(c, new Prg(seed, 2n));
  return c;
};

// --- Byte sink for transcript prefix ---
class ByteSink {
  chunks: Uint8Array[] = [];
  append(bytes: Uint8Array): void { this.chunks.push(bytes); }
  appendHat(p: Hat): void {
    const out = new Uint8Array(512);
    for (let i = 0; i < 128; i++) out.set(u32Bytes(p[i]), 4 * i);
    this.append(out);
  }
  appendCRT(p: CRT): void {
    const out = new Uint8Array(160);
    for (let i = 0; i < 32; i++) {
      out[5 * i] = Number(u64(p.Q0[i]) & 0xffn);
      out.set(u32Bytes(p.P[i]), 5 * i + 1);
    }
    this.append(out);
  }
  appendInt40(x: bigint): void {
    const out = new Uint8Array(5);
    out.set(u32Bytes(x), 0);
    out[4] = Number(u64(BigInt.asIntN(64, x) >> 32n) & 0xffn);
    this.append(out);
  }
  bytes(): Uint8Array { return concatBytes(this.chunks); }
}

const lanesNormBound = 403616040;
const fsOuterPrefix = (pp: LanesParams, com: Commitment, rho: Rho, rel: plusRelation): Uint8Array => {
  const sink = new ByteSink();
  sink.append(ascii(FS_OUTER));
  sink.append(rho.Statement);
  for (const row of pp.B0) for (const h of row) sink.appendHat(h);
  for (const row of pp.B) for (const h of row) sink.appendHat(h);
  for (const a of rel.a) sink.appendCRT(a);
  sink.appendCRT(rel.b);
  sink.appendCRT(rel.t);
  for (const row of roundingG1) for (const x of row) sink.appendInt40(BigInt(x));
  for (const row of roundingG2) for (const x of row) sink.appendInt40(BigInt(x));
  for (const h of com.T0) sink.appendHat(h);
  for (const h of com.T) sink.appendHat(h);
  return sink.bytes();
};

const outerChallenge = (prefix: Uint8Array, w: CRT, rho: Rho, y: CRT[] | null): { c: Poly; digest: Uint8Array } => {
  const wBytes = new ByteSink(); wBytes.appendCRT(w);
  const pre = concatBytes([prefix, wBytes.bytes()]);
  const cb = new Uint8Array(publicRank * 32 * 2);
  rho.Callback(cb, y ?? []);
  const digest = shakeDigest([pre, cb], 32);
  const c: Poly = new Array(32);
  for (let i = 0; i < 32; i++) {
    const b = digest[i];
    c[i] = BigInt((1 - 2 * ((b >> 4) & 1)) * (1 + (b & 15)));
  }
  return { c, digest };
};

// --- LANES / commitment ---
export interface LanesParams { B0: Hat[][]; B: Hat[][] }
export interface Commitment { T0: Hat[]; T: Hat[] }
export interface LanesProof { TN: Hat[]; W: Hat[]; H: Hat; Seed: Uint8Array; Z: Short[] }
export interface PlusProof { C: Poly; F: Poly; Z: Poly[]; Lanes: LanesProof }
export interface RoundProof { T: Commitment; Pi: PlusProof }
export interface Rho { Statement: Uint8Array; Callback: (dst: Uint8Array, y: CRT[]) => void }
export interface plusRelation { a: CRT[]; b: CRT; t: CRT }

const makeHat = (): Hat => new Array(128).fill(0n);
const makePoly = (): Poly => new Array(32).fill(0n);

export function lanesGenerate(pp: LanesParams, rng: Prg): void {
  const one = makeHat();
  for (let i = 0; i < 128; i += 4) one[i] = 21302177n;
  for (let i = 0; i < 7; i++) {
    pp.B0[i] = Array.from({ length: 22 }, makeHat);
    pp.B0[i][i] = one.slice();
    sampleHatPolys(pp.B0[i].slice(7) as unknown as bigint[][], rng);
    // sampleHatPolys writes into existing arrays, slice works since arrays are objects
  }
  for (let i = 0; i < 9; i++) {
    pp.B[i] = Array.from({ length: 22 }, makeHat);
    pp.B[i][7 + i] = one.slice();
    sampleHatPolys(pp.B[i].slice(16) as unknown as bigint[][], rng);
  }
}

export function shortNTT(s: Short): Hat {
  const h = makeHat();
  for (let j = 0; j < 128; j++) h[j] = canonicalHat(BigInt(s[j]));
  hatNTT(h);
  return h;
}

type LanesSecret = Short[];

export function lanesCommit(pub: Commitment, sec: LanesSecret, pp: LanesParams, m: bigint[], rng: Prg): void {
  const r: Hat[] = [];
  for (let i = 0; i < 22; i++) {
    const sc = new Array(128).fill(0);
    sampleS1(sc, rng);
    sec.push(sc);
    r.push(shortNTT(sc));
  }
  pub.T0 = [];
  pub.T = [];
  for (let i = 0; i < 7; i++) pub.T0.push(hatB0(pp.B0[i], r, i));
  for (let i = 0; i < 6; i++) {
    const row = hatB(pp.B[i], r, i);
    for (let j = 0; j < 32; j++) row[4 * j] = i64(row[4 * j] + hatConvert(canonicalHat(m[32 * i + j])));
    hatReduce(row);
    pub.T.push(row);
  }
}

const linearCombination = (a: bigint[][], u: bigint[], gamma: bigint[]): { phi: bigint[]; uGamma: bigint } => {
  const phi = new Array(192).fill(0n);
  let uGamma = 0n;
  for (let j = 0; j < 64; j++) {
    const g = gamma[j];
    for (let i = 0; i < 192; i++) phi[i] = hatReduceCoeff(i64(phi[i] + hatProduct(canonicalHat(a[j][i]), g)));
    uGamma = hatReduceCoeff(i64(uGamma + hatProduct(canonicalHat(u[j]), g)));
  }
  for (let i = 0; i < 192; i++) phi[i] = hatConvert(i64(32n * phi[i]));
  return { phi, uGamma: hatConvert(uGamma) };
};

const addLinearForm = (acc: Hat, phi: bigint[], values: Hat[]): Hat => {
  for (let i = 0; i < 6; i++) {
    for (let j = 0; j < 128; j++) {
      acc[j] = i64(acc[j] + hatProduct(phi[32 * i + Math.floor(j / 4)], values[i][j]));
    }
  }
  hatReduce(acc);
  return acc;
};

const applyB = (pp: LanesParams, x: Hat[]): Hat[] => {
  const values: Hat[] = [];
  for (let i = 0; i < 6; i++) values.push(hatB(pp.B[i], x, i));
  return values;
};

const responseNorm2 = (z: Short[]): number => {
  let sum = 0;
  for (const poly of z) for (const coeff of poly) sum += coeff * coeff;
  return sum;
};

function proveMembership(pi: LanesProof, vOut: Hat, pp: LanesParams, m: bigint[], r: Hat[], y: Hat[], by: Hat[], alpha: Hat[]): Hat {
  const t1 = hatB(pp.B[7], r, 7);
  const t2 = hatB(pp.B[8], r, 8);
  const v = hatB(pp.B[7], y, 7);
  for (let i = 2; i < 6; i++) {
    const ab = hatMul(alpha[i - 2], by[i]);
    const abb = hatMul(ab, by[i]);
    const abbb = hatMul(abb, by[i]);
    for (let j = 0; j < 128; j++) {
      const s = m[32 * i + Math.floor(j / 4)];
      t1[j] = i64(t1[j] + 3n * QHat - 3n * s * abb[j]);
      t2[j] = i64(t2[j] + QHat + (3n * s * s - 1n) * ab[j]);
      v[j] = i64(v[j] + abbb[j]);
    }
  }
  const b8y = hatB(pp.B[8], y, 8);
  pi.TN[1] = hatAdd(t1, b8y);
  hatReduce(t2);
  hatReduce(v);
  for (let j = 0; j < 128; j++) vOut[j] = v[j];
  pi.TN[2] = t2;
  return v;
}

function openMembership(pi: LanesProof, pp: LanesParams, com: Commitment, c: Hat, z: Hat[], bz: Hat[], alpha: Hat[]): Hat {
  let f = hatB(pp.B[8], z, 8);
  const ct = hatMul(c, pi.TN[2]);
  f = hatSub(f, ct);
  let sum = hatMul(c, f);
  for (let i = 2; i < 6; i++) {
    const ct2 = hatMul(c, com.T[i]);
    f = hatSub(bz[i], ct2);
    const plus = hatAdd(f, c);
    const minus = hatSub(f, c);
    let term = hatMul(f, plus);
    term = hatMul(term, minus);
    term = hatMul(alpha[i - 2], term);
    sum = hatAdd(sum, term);
  }
  f = hatB(pp.B[7], z, 7);
  const ct3 = hatMul(c, pi.TN[1]);
  sum = hatAdd(sum, f);
  return hatSub(sum, ct3);
}

export function lanesProve(pi: LanesProof, pp: LanesParams, a: bigint[][], u: bigint[], sec: LanesSecret, m: bigint[], rng: Prg, base: Uint8Array): boolean {
  const g = makeHat();
  sampleHat(g, rng);
  g[0] = 0n;
  hatNTT(g);
  const r: Hat[] = []; const yNTT: Hat[] = []; const y: Short[] = [];
  for (let i = 0; i < 22; i++) r.push(shortNTT(sec[i]));
  const commitG = hatB(pp.B[6], r, 6);
  pi.TN[0] = hatAdd(commitG, g);
  for (let i = 0; i < 22; i++) {
    const sc = new Array(128).fill(0); sampleS2(sc, rng); y.push(sc); yNTT.push(shortNTT(sc));
  }
  pi.W = [];
  for (let i = 0; i < 7; i++) pi.W.push(hatB0(pp.B0[i], yNTT, i));
  const by = applyB(pp, yNTT);
  const alpha: Hat[] = [];
  for (let i = 0; i < 4; i++) alpha.push(makeHat());
  // fsFirstRound needs gamma array; implement combined
  const parts = fsHashParts("round1", base);
  parts.push(innerPolyBytes(pi.TN[0]));
  for (const p of pi.W) parts.push(innerPolyBytes(p));
  const first = shakeDigest(parts, 32);
  sampleHatPolys(alpha, new Prg(first, 0n));
  const gamma = new Array(64).fill(0n); sampleGamma(gamma, first);
  const v = makeHat();
  proveMembership(pi, v, pp, m, r, yNTT, by, alpha);
  const { phi, uGamma } = linearCombination(a, u, gamma);
  pi.H = g.slice();
  for (let j = 0; j < 32; j++) {
    let acc = pi.H[j * 4] + QHat - uGamma;
    for (let i = 0; i < 6; i++) {
      const k = i * 32 + j;
      acc += hatProduct(phi[k], hatConvert(canonicalHat(m[k])));
    }
    pi.H[4 * j] = hatReduceCoeff(i64(acc));
  }
  const vPrime = addLinearForm(hatB(pp.B[6], yNTT, 6), phi, by);
  pi.Seed = fsLastRound(first, pi.TN, pi.H, v, vPrime);
  const c = fsChallenge(pi.Seed);
  pi.Z = [];
  for (let i = 0; i < 22; i++) {
    const prod = shortMul(c, sec[i]);
    const z = prod.slice();
    for (let j = 0; j < 128; j++) {
      const val = z[j] + y[i][j];
      z[j] = ((val + 32768) & 0xffff) - 32768;
    }
    pi.Z.push(z);
  }
  return responseNorm2(pi.Z) < lanesNormBound;
}

export function lanesVerify(pp: LanesParams, a: bigint[][], u: bigint[], com: Commitment, pi: LanesProof, base: Uint8Array): boolean {
  if (responseNorm2(pi.Z) >= lanesNormBound) return false;
  const z: Hat[] = [];
  for (let i = 0; i < 22; i++) z.push(shortNTT(pi.Z[i]));
  const c = fsChallenge(pi.Seed);
  const cNTT = shortNTT(c);
  const w: Hat[] = [];
  for (let i = 0; i < 7; i++) {
    const bz = hatB0(pp.B0[i], z, i);
    const ct = hatMul(cNTT, com.T0[i]);
    w.push(hatSub(bz, ct));
  }
  const alpha: Hat[] = [];
  for (let i = 0; i < 4; i++) alpha.push(makeHat());
  const parts = fsHashParts("round1", base);
  parts.push(innerPolyBytes(pi.TN[0]));
  for (const p of w) parts.push(innerPolyBytes(p));
  const first = shakeDigest(parts, 32);
  sampleHatPolys(alpha, new Prg(first, 0n));
  const gamma = new Array(64).fill(0n); sampleGamma(gamma, first);
  const bz = applyB(pp, z);
  const v = openMembership(pi, pp, com, cNTT, z, bz, alpha);
  const h = pi.H.slice(); hatINTT(h);
  if (h[0] !== 0n) return false;
  const { phi, uGamma } = linearCombination(a, u, gamma);
  const tau = makeHat();
  for (let j = 0; j < 128; j += 4) tau[j] = QHat - uGamma;
  addLinearForm(tau, phi, com.T);
  const lhs = addLinearForm(hatB(pp.B[6], z, 6), phi, bz);
  let rhs = hatAdd(tau, pi.TN[0]);
  rhs = hatSub(rhs, pi.H);
  rhs = hatMul(cNTT, rhs);
  const vPrime = hatSub(lhs, rhs);
  const last = fsLastRound(first, pi.TN, pi.H, v, vPrime);
  return bytesEq(last, pi.Seed);
}
const bytesEq = (a: Uint8Array, b: Uint8Array): boolean => {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
};

// --- rounding / plus ---
const PHI_ETA_BOUND = 1318888n;
const PHI_ETA_M_BOUND = 6256029n;
const Q0_DIGITS: number[][] = [
  [-1,-1,-1,-1],[0,-1,-1,-1],[1,-1,-1,-1],[-1,0,-1,-1],[0,0,-1,-1],[1,0,-1,-1],[-1,1,-1,-1],[0,1,-1,-1],[1,1,-1,-1],
  [-1,-1,0,-1],[0,-1,0,-1],[1,-1,0,-1],[-1,0,0,-1],[0,0,0,-1],[1,0,0,-1],[-1,1,0,-1],[0,1,0,-1],
  [-1,-1,-1,0],[0,-1,-1,0],[1,-1,-1,0],[-1,0,-1,0],[0,0,-1,0],[1,0,-1,0],[-1,1,-1,0],[0,1,-1,0],[1,1,-1,0],
  [-1,-1,0,0],[0,-1,0,0],[1,-1,0,0],[-1,0,0,0],[0,0,0,0],[1,0,0,0],[-1,1,0,0],[0,1,0,0],[1,1,0,0],
  [-1,-1,1,0],[0,-1,1,0],[1,-1,1,0],[-1,0,1,0],[0,0,1,0],[1,0,1,0],[-1,1,1,0],[0,1,1,0],[1,1,1,0],
  [0,-1,0,1],[1,-1,0,1],[-1,0,0,1],[0,0,0,1],[1,0,0,1],[-1,1,0,1],[0,1,0,1],[1,1,0,1],
  [-1,-1,1,1],[0,-1,1,1],[1,-1,1,1],[-1,0,1,1],[0,0,1,1],[1,0,1,1],[-1,1,1,1],[0,1,1,1],[1,1,1,1],
];
const decomposeQ0 = (x: bigint): bigint[] => {
  const out = [0n, 0n, 0n, 0n];
  for (let i = 0; i < 61; i++) {
    const diff = BigInt(i) ^ x;
    const mask = diff === 0n ? -1n : 0n;
    for (let j = 0; j < 4; j++) out[j] |= BigInt(Q0_DIGITS[i][j]) & mask;
  }
  return out;
};
const roundingG1: number[][] = Array.from({ length: 32 }, (_, i) => Array.from({ length: 32 }, (_, j) => (i === j ? 1 : 0)));
const gadget = [1, 3, 9, 17];
const roundingG2: number[][] = Array.from({ length: 32 }, (_, i) => {
  const row = new Array(128).fill(0);
  for (let k = 0; k < 4; k++) row[4 * i + k] = gadget[k];
  return row;
});

const plusNormBad = (z: Poly[], bound: bigint): 0 | 1 => {
  let mask = 0n;
  for (const poly of z) for (const x of poly) {
    const ux = BigInt.asUintN(64, x);
    mask = BigInt.asUintN(64, mask | BigInt.asUintN(64, bound - ux) | BigInt.asUintN(64, ux + bound));
  }
  return (mask >> 63n) !== 0n ? 1 : 0;
};
const plusReject = (z: Poly[], shift: Poly[], bound: bigint, bernoulli: (x: bigint, rng: Prg) => bigint, rng: Prg): boolean => {
  let exponent = 0n;
  for (let i = 0; i < z.length; i++) for (let j = 0; j < 32; j++) exponent = i64(exponent + shift[i][j] * (shift[i][j] - 2n * z[i][j]));
  const coin = bernoulli(exponent, rng) >> 63n;
  return (plusNormBad(z, bound) | Number(coin)) !== 0;
};

const innerRelation = (c: Poly, f: Poly): { a: bigint[][]; u: bigint[] } => {
  const a = Array.from({ length: 64 }, () => new Array(192).fill(0n));
  for (let i = 0; i < 32; i++) {
    a[i][i] = 1n;
    for (let j = 0; j < i; j++) a[j][32 + i] = -c[32 + j - i];
    for (let j = i; j < 32; j++) a[j][32 + i] = c[j - i];
    for (let k = 0; k < 32; k++) a[32 + i][32 + k] = BigInt(roundingG1[i][k]);
    for (let k = 0; k < 128; k++) a[32 + i][64 + k] = -BigInt(roundingG2[i][k]);
  }
  const u = f.slice();
  return { a, u };
};
const roundingRelation = (b: CRT[], v: Poly): plusRelation => {
  const negOne = { Q0: new Array(32).fill(0n), P: new Array(32).fill(0n) };
  negOne.Q0[0] = 60n;
  negOne.P[0] = 773725730n;
  return { a: b, b: negOne, t: roundToCRT(v) };
};
const prefixFor = (pp: LanesParams, com: Commitment, rho: Rho, rel: plusRelation): Uint8Array => fsOuterPrefix(pp, com, rho, rel);
function plusProve(out: PlusProof, rel: plusRelation, pp: LanesParams, com: Commitment, sec: LanesSecret, s: Poly[], m: Poly, u: Poly, witness: bigint[], rng: Prg, rho: Rho): boolean {
  const prefix = prefixFor(pp, com, rho, rel);
  const uCRT = toCRT(u);
  const bu = crtMul(rel.b, uCRT);
  outer: for (;;) {
    const y: Poly[] = []; const yCRT: CRT[] = [];
    for (let i = 0; i < 40; i++) {
      const yp = makePoly();
      samplePhiEta(yp, rng);
      y.push(yp); yCRT.push(toCRT(yp));
    }
    let w = crtDot(rel.a, yCRT);
    w = crtAdd(w, bu);
    const { c, digest } = outerChallenge(prefix, w, rho, yCRT);
    out.C = c;
    const cs: Poly[] = [];
    const Z: Poly[] = [];
    for (let i = 0; i < 40; i++) {
      const csI = polyMul(c, s[i]);
      cs.push(csI);
      Z.push(polyAdd(y[i], csI));
    }
    out.Z = Z;
    const cm = polyMul(c, m);
    out.F = polyAdd(u, cm);
    if (plusReject(Z, cs, PHI_ETA_BOUND, rejPhiEta, rng)) continue;
    if (plusReject([out.F], [cm], PHI_ETA_M_BOUND, rejPhiEtaM, rng)) continue;
    const { a, u: target } = innerRelation(c, out.F);
    return lanesProve(out.Lanes, pp, a, target, sec, witness, rng, fsInnerStatement(digest, Z, out.F));
  }
}
function plusVerify(inp: PlusProof, rel: plusRelation, pp: LanesParams, com: Commitment, rho: Rho): boolean {
  if ((plusNormBad(inp.Z, PHI_ETA_BOUND) | plusNormBad([inp.F], PHI_ETA_M_BOUND)) !== 0) return false;
  const zCRT: CRT[] = inp.Z.map(p => toCRT(p));
  const offset = makePoly();
  for (let i = 0; i < 32; i++) offset[i] = Q0 / 2n;
  const off = polyMul(offset, inp.C);
  const f = polyAdd(inp.F, off);
  const fCRT = toCRT(f), cCRT = toCRT(inp.C);
  let w = crtDot(rel.a, zCRT);
  const bf = crtMul(rel.b, fCRT), ct = crtMul(cCRT, rel.t);
  w = crtAdd(w, bf); w = crtSub(w, ct);
  const prefix = prefixFor(pp, com, rho, rel);
  const { c, digest } = outerChallenge(prefix, w, rho, null);
  if (!polyEq(c, inp.C)) return false;
  const { a, u: target } = innerRelation(inp.C, inp.F);
  return lanesVerify(pp, a, target, com, inp.Lanes, fsInnerStatement(digest, inp.Z, inp.F));
}
const polyEq = (a: Poly, b: Poly): boolean => {
  for (let i = 0; i < 32; i++) if (a[i] !== b[i]) return false;
  return true;
};

function roundingProve(out: RoundProof, pp: LanesParams, b: CRT[], v: Poly, s: Poly[], rng: Prg, rho: Rho): boolean {
  const rel = roundingRelation(b, v);
  const sCRT = s.map(p => toCRT(p));
  let eCRT = crtDot(b, sCRT);
  eCRT = crtSub(eCRT, rel.t);
  const e = fromCRT(eCRT);
  const witness = new Array(192).fill(0n);
  const u = makePoly();
  samplePhiEtaM(u, rng);
  for (let i = 0; i < 32; i++) witness[i] = u[i];
  for (let i = 0; i < 32; i++) {
    const digits = decomposeQ0(e[i]);
    for (let j = 0; j < 4; j++) witness[64 + 4 * i + j] = digits[j];
    e[i] = e[i] - Q0 / 2n;
  }
  for (let i = 0; i < 32; i++) witness[32 + i] = e[i];
  const sec: LanesSecret = [];
  out.T = { T0: [], T: [] };
  lanesCommit(out.T, sec, pp, witness, rng);
  out.Pi = { C: makePoly(), F: makePoly(), Z: [], Lanes: { TN: [], W: [], H: makeHat(), Seed: new Uint8Array(32), Z: [] } };
  return plusProve(out.Pi, rel, pp, out.T, sec, s, e, u, witness, rng, rho);
}

function roundingVerify(pp: LanesParams, b: CRT[], v: Poly, inp: RoundProof, rho: Rho): boolean {
  const rel = roundingRelation(b, v);
  return plusVerify(inp.Pi, rel, pp, inp.T, rho);
}

// --- proof bit wire ---
const MAGIC = ascii("LaVF\x01");
class BitWire {
  data: Uint8Array; pos = 0; reading: boolean; bad = false;
  constructor(data: Uint8Array, reading: boolean) { this.data = data; this.reading = reading; }
  bits(value: number, width: number): number {
    if (this.bad) return 0;
    let out = 0;
    for (let i = width - 1; i >= 0; i--) {
      const at = Math.floor(this.pos / 8);
      const shift = 7 - (this.pos % 8);
      if (this.reading) {
        if (at >= this.data.length) { this.bad = true; return 0; }
        out = (out << 1) | ((this.data[at] >> shift) & 1);
      } else {
        if (this.pos % 8 === 0) {
          const next = new Uint8Array(this.data.length + 1);
          // bit wire writes by append; use dynamic array? simpler encode builds number[]
        }
      }
      this.pos++;
    }
    return out;
  }
}
// Re-implement encoder as number[] byte array to match Go append semantics.
class BitWriter {
  data: number[] = []; bitLen = 0;
  constructor(prefix: Uint8Array) { for (const b of prefix) this.data.push(b); this.bitLen = 8 * this.data.length; }
  bits(value: number, width: number): void {
    for (let i = width - 1; i >= 0; i--) {
      const byte = Math.floor(this.bitLen / 8);
      const shift = 7 - (this.bitLen % 8);
      if (this.bitLen % 8 === 0) this.data.push(0);
      if ((value >>> i) & 1) this.data[byte] |= 1 << shift;
      this.bitLen++;
    }
  }
  truncated(value: number, width: number, short: number): void {
    if (value < short) this.bits(value, width);
    else this.bits(value + short, width + 1);
  }
  rice(value: number, k: number, bound: number): void {
    void bound;
    const q = value >>> k;
    for (let i = q; i > 0; i--) this.bits(0, 1);
    this.bits(1, 1);
  }
  coefficientChallenge(x: number): void { // x int64 small
    const sign = x < 0 ? 1 : 0;
    const mag = Math.abs(x);
    this.bits(((sign << 4) | ((mag - 1) & 15)) >>> 0, 5);
  }
  coefficientTruncated(x: bigint): void {
    const ux = Number(BigInt.asUintN(32, x));
    this.truncated(ux, 26, (1 << 27) - 67112897);
  }
  coefficientRice(x: bigint, k: number, bound: number): void {
    const sign = x < 0n ? 1 : 0;
    let mag = x < 0n ? -x : x;
    this.bits(sign, 1);
    // x is uint32 magnitude; rice writes q ones (if q>0) then 1
    this.rice(Number(BigInt.asUintN(32, mag)), k, bound);
  }
  polyChallenge(poly: bigint[]): void { for (let i = 0; i < 32; i++) { const v = Number(poly[i]); const sign = v < 0 ? 1 : 0; const mag = Math.abs(v); this.bits(((sign << 4) | ((mag - 1) & 15)) >>> 0, 5); } }
  polyTruncated(poly: bigint[]): void { for (let i = 0; i < 32; i++) this.coefficientTruncated(poly[i]); }
  polyRice(poly: bigint[], k: number, bound: number): void { for (let i = 0; i < 32; i++) this.coefficientRice(poly[i], k, bound); }
  hats(polys: bigint[][]): void { for (const p of polys) this.polyTruncated(p); }
  shorts(polys: number[][]): void { for (const p of polys) this.polyRice(p.map(x => BigInt(x)), 7, 32768); }
  finish(): Uint8Array { return Uint8Array.from(this.data); }
}

class BitReader {
  data: Uint8Array; pos = 0; bad = false;
  constructor(data: Uint8Array) { this.data = data; }
  bits(width: number): number {
    if (this.bad) return 0;
    let out = 0;
    for (let i = 0; i < width; i++) {
      const at = Math.floor(this.pos / 8);
      const shift = 7 - (this.pos % 8);
      if (at >= this.data.length) { this.bad = true; return 0; }
      out = (out << 1) | ((this.data[at] >> shift) & 1);
      this.pos++;
    }
    return out >>> 0;
  }
  truncated(width: number, short: number): number {
    const prefix = this.bits(width);
    if (prefix < short) return prefix;
    return (2 * prefix + this.bits(1) - short) >>> 0;
  }
  rice(k: number, bound: number): number {
    let x = this.bits(k);
    while (!this.bad && x <= bound) {
      if (this.bits(1) === 1) return x;
      x += 1 << k;
    }
    this.bad = true; return 0;
  }
  challenge(): bigint {
    const word = this.bits(5);
    let value = BigInt((word & 15) + 1);
    if (word & 16) value = -value;
    return value;
  }
  residue(): bigint { return BigInt(this.truncated(26, (1 << 27) - 67112897)); }
  riceCoeff(k: number, bound: number): bigint {
    const sign = this.bits(1);
    let mag = BigInt(this.rice(k, bound));
    if (sign === 1) { if (mag === 0n) { this.bad = true; return 0n; } return -mag; }
    return mag;
  }
  polyChallenge(): bigint[] { const a = new Array(32); for (let i = 0; i < 32; i++) a[i] = this.challenge(); return a; }
  polyResidue(): bigint[] { const a = new Array(32); for (let i = 0; i < 32; i++) a[i] = this.residue(); return a; }
  polyRice(k: number, bound: number): bigint[] { const a = new Array(32); for (let i = 0; i < 32; i++) a[i] = this.riceCoeff(k, bound); return a; }
  shorts(): number[][] { const out: number[][] = []; for (let i = 0; i < 22; i++) { const p = new Array(128); for (let j = 0; j < 128; j++) { const v = this.riceCoeff(7, 32768); const n = Number(v); if (n < -32768 || n > 32767) this.bad = true; p[j] = n; } out.push(p); } return out; }
}

export function encodeProof(proof: RoundProof): Uint8Array {
  const prefix = new Uint8Array(5 + 32);
  prefix.set(MAGIC, 0);
  prefix.set(proof.Pi.Lanes.Seed, 5);
  const w = new BitWriter(prefix);
  w.polyChallenge(proof.Pi.C);
  for (const p of proof.Pi.Z) w.polyRice(p, 17, 1318888);
  w.polyRice(proof.Pi.F, 19, 6256029);
  for (const h of proof.T.T0) w.polyTruncated(h);
  for (const h of proof.T.T) w.polyTruncated(h);
  for (const h of proof.Pi.Lanes.TN) w.polyTruncated(h);
  w.polyTruncated(proof.Pi.Lanes.H);
  for (const z of proof.Pi.Lanes.Z) w.polyRice(z.map(x => BigInt(x)), 7, 32768);
  return w.finish();
}

export function decodeProof(data: Uint8Array): RoundProof | null {
  if (data.length < 5 + 32) return null;
  for (let i = 0; i < 5; i++) if (data[i] !== MAGIC[i]) return null;
  const seed = data.slice(5, 5 + 32);
  const body = data.subarray(5 + 32);
  const r = new BitReader(body);
  const C = r.polyChallenge();
  if (r.bad) console.error("after C", r.pos);
  const Z: Poly[] = []; for (let i = 0; i < 40; i++) { Z.push(r.polyRice(17, 1318888)); if (r.bad && i<3) console.error("bad Z",i,r.pos); }
  if (r.bad) console.error("after Z", r.pos);
  const F = r.polyRice(19, 6256029);
  if (r.bad) console.error("after F", r.pos);
  const T0: Hat[] = []; for (let i = 0; i < 7; i++) { T0.push(r.polyResidue()); if (r.bad) { console.error("bad T0",i,r.pos); break; } }
  if (r.bad) console.error("after T0", r.pos);
  const T: Hat[] = []; for (let i = 0; i < 6; i++) T.push(r.polyResidue());
  if (r.bad) console.error("after T", r.pos);
  const TN: Hat[] = []; for (let i = 0; i < 3; i++) TN.push(r.polyResidue());
  const H = r.polyResidue();
  if (r.bad) console.error("after H", r.pos);
  const innerZ = r.shorts();
  if (r.bad || Math.ceil(r.pos / 8) !== body.length) { console.error('LAVDBG bad',r.bad,'pos',r.pos,'bytes',Math.ceil(r.pos/8),'len',body.length); return null; }
  const pad = r.bits((-r.pos) & 7);
  if (pad !== 0) { console.error('LAVDBG pad',pad,'pos',r.pos); return null; }
  return { T: { T0, T }, Pi: { C, F, Z, Lanes: { TN, W: [], H, Seed: seed, Z: innerZ } } };
}

// --- public typed definitions / exports ---
export const secretRank = 40;
export const publicRank = 48;
export const roundBits = 26;
export const rejectionBound = 33523200n;
export const SeedSize = 32;
export const OutputSize = 128;
export const VerifyingKeySize = publicRank * OutputSize;

export interface expanded { lanes: LanesParams; a: CRT[][] }
export interface PublicParams { seed: Uint8Array; data: expanded }
export interface VerifyingKey { pp: PublicParams; t: Poly[] }
export interface ProvingKey { s: Poly[]; vk: VerifyingKey }
export interface Output { v: Poly }
export type RawProof = RoundProof;

export function newPublicParams(seed: Uint8Array): PublicParams {
  const pp: PublicParams = { seed: seed.slice(), data: { lanes: { B0: [], B: [] }, a: [] } };
  const rng = new Prg(seed, 0n);
  lanesGenerate(pp.data.lanes, rng);
  for (let i = 0; i < publicRank; i++) {
    const row: CRT[] = [];
    for (let j = 0; j < secretRank; j++) row.push({ Q0: new Array(32).fill(0n), P: new Array(32).fill(0n) });
    // sampleCRT writes into row CRT elements
    sampleCRT(row, rng);
    pp.data.a.push(row);
  }
  return pp;
}

export function sampleTernaryOut(out: Poly[], rng: Prg): void {
  const draw = rng.draw();
  for (const poly of out) for (let j = 0; j < 32; j++) poly[j] = (rng.drawBelow(draw, 1, 255n) % 3n) - 1n;
}

export function newProvingKey(pp: PublicParams, seed: Uint8Array): ProvingKey {
  const s: Poly[] = Array.from({ length: 40 }, makePoly);
  sampleTernaryOut(s, new Prg(seed, 0n));
  const sNTT: CRT[] = [];
  for (let i = 0; i < 40; i++) {
    const x = toCRT(s[i]);
    pNTT(x.P);
    sNTT.push(x);
  }
  const t: Poly[] = [];
  for (let i = 0; i < 48; i++) {
    const x = crtDotNTT(pp.data.a[i], sNTT);
    pINTT(x.P);
    t.push(crtRound(x));
  }
  return { s, vk: { pp, t } };
}

export const transformed = (vk: VerifyingKey): CRT[] => vk.t.map(p => {
  const x = roundToCRT(p);
  pNTT(x.P);
  return x;
});

export function reconstruct(pp: expanded, pi: PlusProof, qt: CRT[]): Poly[] {
  const z = pi.Z.map(p => {
    const x = toCRT(p);
    pNTT(x.P);
    return x;
  });
  const c = toCRT(pi.C);
  pNTT(c.P);
  const w: Poly[] = [];
  for (let i = 0; i < 48; i++) {
    const az = crtDotNTT(pp.a[i], z);
    const ct = crtMulNTT(c, qt[i]);
    const x = crtSub(az, ct);
    pINTT(x.P);
    w.push(fromCRT(x));
  }
  return w;
}

export function highBits(x: bigint): bigint {
  return (i64(x + (1n << BigInt(roundBits - 1)) - 1n)) >> BigInt(roundBits);
}

export function writeHigh(dst: Uint8Array, poly: Poly): void {
  for (let i = 0; i < 32; i++) {
    const v = Number(u64(highBits(poly[i])) & 0xffffn);
    dst[2 * i] = v & 0xff;
    dst[2 * i + 1] = (v >> 8) & 0xff;
  }
}

export function accepted(w: Poly[]): boolean {
  let reject = 0n;
  for (const poly of w) for (const x of poly) {
    const high = highBits(x);
    const low = i64(x - (high << BigInt(roundBits)));
    reject = BigInt.asUintN(64, reject | u64(rejectionBound - low) | u64(low + rejectionBound));
  }
  return (reject >> 63n) === 0n;
}

export function prove(sk: ProvingKey, msg: Uint8Array, seed: Uint8Array, ppA: CRT[][]): { value: Poly; raw: RawProof } {
  const vk = sk.vk; const pp = vk.pp.data;
  const b: CRT[] = Array.from({ length: 40 }, () => ({ Q0: new Array(32).fill(0n), P: new Array(32).fill(0n) }));
  gCRT(b, msg);
  const s = sk.s.map(p => toCRT(p));
  const x = crtDot(b, s);
  const value = crtRound(x);
  const stmt = fsStatement(vk.pp.seed, vk.t, value, msg);
  const rho: Rho = { Statement: stmt, Callback: (dst, y) => writeHighAll(dst, y as any, ppA) };
  const coins = fsCoins(seed, stmt);
  const rng1 = new Prg(coins, 0n);
  const qt = transformed(vk);
  const raw: RawProof = { T: { T0: [], T: [] }, Pi: { C: makePoly(), F: makePoly(), Z: [], Lanes: { TN: [], W: [], H: makeHat(), Seed: new Uint8Array(32), Z: [] } } };
  for (;;) {
    if (!roundingProve(raw, pp.lanes, b, value, sk.s, rng1, rho)) continue;
    const w = reconstruct(pp, raw.Pi, qt);
    if (accepted(w)) return { value, raw };
  }
}

function writeHighAll(dst: Uint8Array, y: CRT[], ppA: CRT[][]): void {
  const transformed = y.map(c => {
    const z = { Q0: c.Q0.slice(), P: c.P.slice() };
    pNTT(z.P);
    return z;
  });
  for (let i = 0; i < 48; i++) {
    const x = crtDotNTT(ppA[i], transformed);
    pINTT(x.P);
    writeHigh(dst.subarray(i * 64, i * 64 + 64), fromCRT(x));
  }
}

export function verify(vk: VerifyingKey, msg: Uint8Array, value: Poly, raw: RawProof): boolean {
  const pp = vk.pp.data;
  const b: CRT[] = Array.from({ length: 40 }, () => ({ Q0: new Array(32).fill(0n), P: new Array(32).fill(0n) }));
  gCRT(b, msg);
  const qt = transformed(vk);
  const w = reconstruct(pp, raw.Pi, qt);
  const rho: Rho = {
    Statement: fsStatement(vk.pp.seed, vk.t, value, msg),
    Callback: (dst, _y) => { for (let i = 0; i < 48; i++) writeHigh(dst.subarray(i * 64, i * 64 + 64), w[i]); },
  };
  return roundingVerify(pp.lanes, b, value, raw, rho);
}

export function encodePoly(p: Poly): Uint8Array {
  const out = new Uint8Array(128);
  for (let i = 0; i < 32; i++) out.set(u32Bytes(p[i]), 4 * i);
  return out;
}
export function decodePoly(src: Uint8Array): Poly | null {
  const out = new Array(32);
  for (let i = 0; i < 32; i++) {
    const off = 4 * i;
    const c = BigInt(src[off]) | (BigInt(src[off + 1]) << 8n) | (BigInt(src[off + 2]) << 16n) | (BigInt(src[off + 3]) << 24n);
    if (c >= P) return null;
    out[i] = c;
  }
  return out;
}

export type { Poly } from "./ring";
