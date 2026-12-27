// Direct TypeScript port of the Lav128FS randomness layer (AES-256-CTR PRG,
// SHAKE256 sampling, CDT/Gaussian samplers). Go uint64 arithmetic is BigInt.

import { shake256 } from "@noble/hashes/sha3";
import { Q0, P, QHat } from "./ring";

const MASK64 = (1n << 64n) - 1n;
const u64 = (x: bigint): bigint => BigInt.asUintN(64, x);
const MASK63 = (1n << 63n) - 1n;

const concatBytes = (parts: Uint8Array[]): Uint8Array => {
  let len = 0;
  for (const p of parts) len += p.length;
  const out = new Uint8Array(len);
  let off = 0;
  for (const p of parts) { out.set(p, off); off += p.length; }
  return out;
};
export const shakeDigest = (parts: Uint8Array[], n: number): Uint8Array => {
  const h = shake256.create({ dkLen: n });
  for (const p of parts) h.update(p);
  return h.xof(n);
};
export class ShakeXof {
  private h: any;
  constructor(parts: Uint8Array[]) {
    this.h = shake256.create({ dkLen: 1 });
    for (const p of parts) this.h.update(p);
  }
  read(n: number): Uint8Array { return this.h.xof(n); }
}

// --- AES-256 block cipher (FIPS-197) ---
const SBOX = new Uint8Array([
  0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
  0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
  0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
  0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
  0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
  0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
  0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
  0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
  0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
  0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
  0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
  0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
  0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
  0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
  0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
  0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
]);
const RCON = new Uint8Array([0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,0x1b,0x36,0x6c,0xd8,0xab,0x53]);
const xtime = (x: number): number => ((x << 1) ^ ((x >> 7) * 0x1b)) & 0xff;

function aesKeySchedule256(key: Uint8Array): Uint8Array {
  if (key.length !== 32) throw new Error("AES-256 key must be 32 bytes");
  const w = new Uint8Array(15 * 16);
  w.set(key, 0);
  let bytes = 32;
  let rconIdx = 0;
  while (bytes < 15 * 16) {
    let t;
    if (bytes % 32 === 0) {
      t = [SBOX[w[bytes - 4]], SBOX[w[bytes - 3]], SBOX[w[bytes - 2]], SBOX[w[bytes - 1]]];
      // rotate left by 1
      t = [t[1], t[2], t[3], t[0]];
      t[0] ^= RCON[rconIdx++];
      for (let i = 0; i < 4; i++) w[bytes + i] = w[bytes - 32 + i] ^ t[i];
      bytes += 4;
    } else if (bytes % 32 === 16) {
      for (let i = 0; i < 4; i++) w[bytes + i] = w[bytes - 32 + i] ^ SBOX[w[bytes - 4 + i]];
      bytes += 4;
    } else {
      w[bytes] = w[bytes - 32] ^ w[bytes - 4];
      bytes++;
    }
  }
  return w;
}

function aes256EncryptBlock(input: Uint8Array, roundKeys: Uint8Array): Uint8Array {
  const s = new Uint8Array(16);
  for (let i = 0; i < 16; i++) s[i] = input[i];
  const addRoundKey = (r: number) => {
    const off = r * 16;
    for (let i = 0; i < 16; i++) s[i] ^= roundKeys[off + i];
  };
  addRoundKey(0);
  for (let round = 1; round <= 14; round++) {
    // SubBytes
    for (let i = 0; i < 16; i++) s[i] = SBOX[s[i]];
    // ShiftRows: state is column-major (bytes 4*c + r), row r shifts left by r
    const tmp = s.slice();
    for (let r = 0; r < 4; r++) {
      for (let c = 0; c < 4; c++) {
        const srcC = (c + r) % 4;
        s[4 * c + r] = tmp[4 * srcC + r];
      }
    }
    if (round !== 14) {
      // MixColumns
      for (let c = 0; c < 4; c++) {
        const i = 4 * c;
        const s0 = s[i], s1 = s[i + 1], s2 = s[i + 2], s3 = s[i + 3];
        s[i]     = xtime(s0) ^ (xtime(s1) ^ s1) ^ s2 ^ s3;
        s[i + 1] = s0 ^ xtime(s1) ^ (xtime(s2) ^ s2) ^ s3;
        s[i + 2] = s0 ^ s1 ^ xtime(s2) ^ (xtime(s3) ^ s3);
        s[i + 3] = (xtime(s0) ^ s0) ^ s1 ^ s2 ^ xtime(s3);
      }
    }
    addRoundKey(round);
  }
  return s;
}

class AesCtrStream {
  private rk: Uint8Array;
  private counter: Uint8Array;
  private buf: Uint8Array = new Uint8Array(16);
  private pos = 16;
  constructor(key: Uint8Array, iv: Uint8Array) {
    this.rk = aesKeySchedule256(key);
    this.counter = iv.slice();
  }
  private refill(): void {
    this.buf = aes256EncryptBlock(this.counter, this.rk);
    // Go cipher blocks increment the whole block as a big-endian 128-bit number
    // starting at the last byte.
    for (let i = 15; i >= 0; i--) {
      this.counter[i] = (this.counter[i] + 1) & 0xff;
      if (this.counter[i] !== 0) break;
    }
    this.pos = 0;
  }
  xor(data: Uint8Array): void {
    for (let i = 0; i < data.length; i++) {
      if (this.pos >= 16) this.refill();
      data[i] ^= this.buf[this.pos++];
    }
  }
}

const u64le = (buf: Uint8Array, off = 0): bigint => {
  let x = 0n;
  for (let i = 7; i >= 0; i--) x = (x << 8n) | BigInt(buf[off + i] || 0);
  return x;
};
const putU64le = (buf: Uint8Array, off: number, x: bigint): void => {
  const y = u64(x);
  for (let i = 0; i < 8; i++) buf[off + i] = Number((y >> BigInt(8 * i)) & 0xffn);
};

export class Prg {
  private stream: AesCtrStream;
  constructor(seed: Uint8Array, nonce: bigint) {
    if (seed.length !== 32) throw new Error("PRG seed must be 32 bytes");
    const iv = new Uint8Array(16);
    putU64le(iv, 0, nonce);
    // Go AesCtr IV: little endian nonce in first 8 bytes; rest zeros
    // but cipher.NewCTR increments the whole 16-byte block from the right.
    this.stream = new AesCtrStream(seed, iv);
  }
  fill(out: Uint8Array): void {
    out.fill(0);
    this.stream.xor(out);
  }
  draw(): (width: number) => bigint {
    const block = new Uint8Array(64);
    let pos = 64;
    return (width: number): bigint => {
      if (pos + width > 64) {
        this.fill(block);
        pos = 0;
      }
      const word = new Uint8Array(8);
      word.set(block.subarray(pos, pos + width), 0);
      pos += width;
      return u64le(word);
    };
  }
  drawBelow(draw: (w: number) => bigint, width: number, limit: bigint): bigint {
    for (;;) {
      const x = draw(width);
      if (x < limit) return x;
    }
  }
}

const sampleCRTWith = (out: CRTLike[], draw: (w: number) => bigint): void => {
  for (let i = 0; i < out.length; i++) {
    for (let j = 0; j < 32; j++) {
      out[i].Q0[j] = drawQ0(draw);
      out[i].P[j] = drawP(draw);
    }
  }
};
type CRTLike = { Q0: bigint[]; P: bigint[] };
const drawQ0 = (draw: (w: number) => bigint): bigint => {
  for (;;) { const x = draw(1); if (x < 244n) return x % Q0; }
};
const drawP = (draw: (w: number) => bigint): bigint => {
  for (;;) { const x = draw(5); if (x < 1097498362337n) return x % P; }
};
export const sampleCRT = (out: CRTLike[], ctx: Prg): void => sampleCRTWith(out, ctx.draw());

export const gCRT = (out: CRTLike[], msg: Uint8Array): void => {
  const xof = new ShakeXof([msg]);
  const cache = new Uint8Array(8);
  const draw = (width: number): bigint => {
    cache.fill(0);
    cache.set(xof.read(width).subarray(0, width), 0);
    return u64le(cache, 0);
  };
  for (let i = 0; i < out.length; i++) {
    for (let j = 0; j < 32; j++) {
      out[i].Q0[j] = drawQ0(draw);
      out[i].P[j] = drawP(draw);
    }
  }
};

export const sampleTernary = (out: bigint[][], ctx: Prg): void => {
  const draw = ctx.draw();
  for (const poly of out) for (let j = 0; j < 32; j++) {
    const x = ctx.drawBelow(draw, 1, 255n);
    poly[j] = (x % 3n) - 1n;
  }
};

const sampleHatWith = (out: bigint[], draw: (w: number) => bigint): void => {
  const limit = (1n << 32n) - ((1n << 32n) % QHat);
  for (let i = 0; i < 128; i++) out[i] = ctxDrawBelow(draw, 4, limit) % QHat;
};
const ctxDrawBelow = (draw: (w: number) => bigint, width: number, limit: bigint): bigint => {
  for (;;) { const x = draw(width); if (x < limit) return x; }
};
export const sampleHat = (out: bigint[], ctx: Prg): void => sampleHatWith(out, ctx.draw());
export const sampleHatPolys = (out: bigint[][], ctx: Prg): void => {
  const draw = ctx.draw();
  for (const p of out) sampleHatWith(p, draw);
};

export const sampleChallenge = (out: number[], ctx: Prg): void => {
  out.fill(0);
  const draw = ctx.draw();
  let signs = Number(draw(6));
  for (let i = 0; i < 4; i++) {
    for (let j = 21; j < 32; j++) {
      let x = Number(draw(1) & 31n);
      while (x > j) x = Number(draw(1) & 31n);
      out[4 * j + i] = out[4 * x + i];
      out[4 * x + i] = 1 - 2 * (signs & 1);
      signs = Math.floor(signs / 2);
    }
  }
};

// --- Gaussian samplers ---
const CDT: [bigint, bigint][] = [
  [2200310400551559144n, 3327841033070651387n],
  [7912151619254726620n, 380075531178589176n],
  [5167367257772081627n, 11604843442081400n],
  [5081592746475748971n, 90134450315532n],
  [6522074513864805092n, 175786317361n],
  [2579734681240182346n, 85801740n],
  [8175784047440310133n, 10472n],
  [2947787991558061753n, 0n],
  [22489665999543n, 0n],
];
// Float64 bits from Go math.Float64frombits values (full 64-bit literals).
const exp2: number[] = [
  "3e833b70ffa2c5d4", "3eb4a480fda7e6e1", "3ef01b254493363f", "3f242e0e0aa273cc",
  "3f55d8a2334ed31b", "3f83b2aa56db0f1a", "3fac6b08e11fc57e", "3fcebfbdff556072",
  "3fe62e42fefa7fe6"
].map(s => {
  const dv = new DataView(new ArrayBuffer(8));
  dv.setBigUint64(0, BigInt("0x" + s));
  return dv.getFloat64(0);
}).concat([1]);
const f64Bits = (x: number): bigint => {
  const dv = new DataView(new ArrayBuffer(8));
  dv.setFloat64(0, x);
  return dv.getBigUint64(0);
};

function cdtSample(low: bigint, high: bigint): bigint {
  low &= MASK63;
  high &= MASK63;
  let x = 0n;
  for (const [t0, t1] of CDT) {
    // subtract with borrow
    const d0 = low - t0;
    const borrow0 = d0 < 0n ? 1n : 0n;
    const lowNext = u64(d0);
    const d1 = high - t1 - borrow0;
    const borrow1 = d1 < 0n ? 1n : 0n;
    // Go discards the result value; uses borrow from second subtraction
    x += borrow1;
    void lowNext;
  }
  return x;
}

const fma = (a: number, b: number, c: number): number => {
  // JS lacks Math.fma; GPU/Bun may not; plain product+add is close but keep helper for replacement.
  return a * b + c;
};

function gaussianAcceptBit(x: bigint, draw: bigint, extra: number, negInvK2: number): bigint {
  const v = Number(x) * negInvK2;
  const whole = Math.floor(v);
  const fraction = v - whole;
  let sum = exp2[0];
  for (let i = 1; i < exp2.length; i++) sum = fma(sum, fraction, exp2[i]);
  const res = BigInt.asUintN(64, (BigInt(Math.trunc(whole)) << 52n) + f64Bits(sum));
  const mantissa = (res & ((1n << 52n) - 1n)) | (1n << 52n);
  const exponent = 1n << BigInt(((res >> 52n) + 20n - 1023n) & 63n);
  const randomExp = (draw >> 53n) | (BigInt(extra) << 11n);
  const drawMask = (1n << 53n) - 1n;
  const ltMantissa = (draw & drawMask) < mantissa;
  const ltExponent = randomExp < exponent;
  const diff = res ^ (1023n << 52n); // oneBits = 1023<<52
  const equalOne = 1n ^ ((diff | BigInt.asUintN(64, -diff)) >> 63n);
  return (equalOne | (ltMantissa && ltExponent ? 1n : 0n)); // Go returns bit mask; caller tests !=0
}

const gaussianMod40 = (x: bigint, k: bigint, reciprocal: bigint): bigint => {
  const r = x - ((x * reciprocal) >> 40n) * k;
  const d = r - k;
  return d < 0n ? d + k : d;
};

interface GaussDist { k: bigint; width: number; words: number; batchSize: number; limit: bigint; reduce: (x: bigint) => bigint }
const s1: GaussDist = { k: 7n, width: 1, words: 34, batchSize: 256, limit: 252n, reduce: x => BigInt(Number(x & 0xffffffffn) % 7) };
const s2: GaussDist = { k: 308n, width: 3, words: 17, batchSize: 256, limit: 16777068n, reduce: x => BigInt(Number(x & 0xffffffffn) % 308) };
const phiEta: GaussDist = { k: 258812n, width: 5, words: 15, batchSize: 320, limit: 1099511537224n, reduce: x => gaussianMod40(x, 258812n, 1099511627776n / 258812n) };
const phiEtaM: GaussDist = { k: 1227652n, width: 5, words: 15, batchSize: 320, limit: 1099510911892n, reduce: x => gaussianMod40(x, 1227652n, 1099511627776n / 1227652n) };

function uniform(tail: Uint8Array, d: GaussDist): { out: bigint[]; signs: number; ok: boolean } {
  const signOffset = d.words * d.width;
  const signs = tail[signOffset];
  const out: bigint[] = [];
  for (let offset = 0; offset < signOffset; offset += d.width) {
    const word = new Uint8Array(8);
    word.set(tail.subarray(offset, offset + d.width), 0);
    const x = u64le(word);
    if (x < d.limit) {
      out.push(d.reduce(x));
      if (out.length === 8) return { out, signs, ok: true };
    }
  }
  return { out, signs, ok: false };
}

function gaussianSamples(out: bigint[], ctx: Prg, d: GaussDist): void {
  const batch = new Uint8Array(320);
  const negInvK2 = -1.0 / Number(d.k * d.k);
  let written = 0;
  while (written < out.length) {
    ctx.fill(batch.subarray(0, d.batchSize));
    // Go fills batch[:batchSize], but its uniform reads tail batch[200:batchSize]
    if (d.batchSize <= 200) throw new Error("bad gauss batch");
    const u = uniform(batch.subarray(200, d.batchSize), d);
    if (!u.ok) continue;
    for (let i = 0; i < 8 && written < out.length; i++) {
      const halfOff = 100 * Math.floor(i / 4);
      const lane = i % 4;
      const low = u64le(batch, halfOff + 8 * lane);
      const high = u64le(batch, halfOff + 32 + 8 * lane);
      const draw = u64le(batch, halfOff + 64 + 8 * lane);
      const x = cdtSample(low, high) * d.k;
      const y = u.out[i];
      const z = x + y;
      const sign = BigInt((u.signs >> i) & 1);
      const accepted = gaussianAcceptBit((z + x) * y, draw, batch[halfOff + 96 + lane], negInvK2);
      const magnitudeOrSign = z | sign;
      const signBit = (magnitudeOrSign | BigInt.asUintN(64, -magnitudeOrSign)) >> 63n; // nonzero
      if ((accepted & signBit) !== 0n) {
        const v = (z ^ -sign) + sign;
        out[written++] = v;
      }
    }
  }
}
export const sampleS1 = (out: number[], ctx: Prg): void => {
  const tmp = new Array(out.length); gaussianSamples(tmp as any, ctx, s1);
  for (let i = 0; i < out.length; i++) out[i] = Number(tmp[i]);
};
export const sampleS2 = (out: number[], ctx: Prg): void => {
  const tmp = new Array(out.length); gaussianSamples(tmp as any, ctx, s2);
  for (let i = 0; i < out.length; i++) out[i] = Number(tmp[i]);
};
export const samplePhiEta = (out: bigint[], ctx: Prg): void => gaussianSamples(out, ctx, phiEta);
export const samplePhiEtaM = (out: bigint[], ctx: Prg): void => gaussianSamples(out, ctx, phiEtaM);

function rejBernoulli(x: bigint, draw: bigint, k: bigint): bigint {
  const mu = (1 + 1 / 288) / Math.log(2);
  const invK2 = 1 / Number(k * k);
  const v = Number(x) * invK2 - mu;
  const whole = Math.floor(v);
  const fraction = v - whole;
  let sum = exp2[0];
  for (let i = 1; i < exp2.length; i++) sum = sum * fraction + exp2[i];
  const res = BigInt.asUintN(64, (BigInt(Math.trunc(whole)) << 52n) + f64Bits(sum));
  const mantissa = (res & ((1n << 52n) - 1n)) | (1n << 52n);
  const exponent = 1n << BigInt((((res >> 52n) + 12n - 1023n)) & 63n);
  const oneBits = 1023n << 52n;
  const t1 = (res - oneBits) | (oneBits - res);
  const t2 = BigInt.asUintN(64, (draw & ((1n << 53n) - 1n)) - mantissa);
  const t3 = ((draw >> 53n) - exponent) & MASK63;
  return (t1 & ((1n << 63n) ^ (t2 & t3))) & MASK64;
}

export const rejPhiEta = (x: bigint, ctx: Prg): bigint => {
  const block = new Uint8Array(64); ctx.fill(block);
  return rejBernoulli(x, u64le(block), 258812n);
};
export const rejPhiEtaM = (x: bigint, ctx: Prg): bigint => {
  const block = new Uint8Array(64); ctx.fill(block);
  return rejBernoulli(x, u64le(block), 1227652n);
};
