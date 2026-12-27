// Direct TypeScript port of the Lav128FS Go core ring arithmetic.
// Every int64/uint64 operation preserves Go's wraparound semantics via BigInt.

export type Poly = bigint[];          // 32 coefficients, Z/(61*p)[X]/(X^32+1) mod q
export type CRT = { Q0: bigint[]; P: bigint[] };
export type Hat = bigint[];           // 128 coefficients, Z/qhat[X]/(X^128+1) in quartic NTT basis
export type Short = number[];         // signed int16 coefficients

export const Q0 = 61n;
export const P = 2281701377n;
export const QHat = 67112897n;
const MASK64 = (1n << 64n) - 1n;
const MASK32 = (1n << 32n) - 1n;
const MASK16 = (1n << 16n) - 1n;
export const u64 = (x: bigint): bigint => BigInt.asUintN(64, x);
export const i64 = (x: bigint): bigint => BigInt.asIntN(64, x);
const i32 = (x: bigint): bigint => BigInt.asIntN(32, x);
const recipQ0 = MASK64 / Q0;
const recipP = MASK64 / P;
const recipQHat = MASK64 / QHat;

// Plantard multiplication: ((uint64(a) * b) >> 32 + 1) * q >> 32
export function mulConst(a: bigint, b: bigint, q: bigint): bigint {
  const x = u64(u64(a) * u64(b));
  return i64(((((x >> 32n) + 1n) * q) >> 32n));
}

export function pProduct(a: bigint, b: bigint): bigint {
  return mulConst(a, u64(b * 5206161166958592001n), P);
}
export function hatProduct(a: bigint, b: bigint): bigint {
  return mulConst(a, u64(b * 4458602998682878017n), QHat);
}
export function hatConvert(a: bigint): bigint {
  return mulConst(a, 5855145954016288630n, QHat);
}

export function correct(r: bigint, q: bigint): bigint {
  return r + ((r >> 63n) & q);
}

export function reduceSigned(a: bigint, q: bigint, reciprocal: bigint): bigint {
  const sign = (a >> 63n);
  const magnitude = u64((a ^ sign) - sign);
  const quotient = (magnitude * reciprocal) >> 64n;
  let r = i64(magnitude - quotient * q);
  r = correct(r - q, q);
  return correct((r ^ sign) - sign, q);
}

const reduceQ0 = (a: bigint) => reduceSigned(a, Q0, recipQ0);
const reduceP = (a: bigint) => reduceSigned(a, P, recipP);
export const hatReduceCoeff = (a: bigint) => reduceSigned(a, QHat, recipQHat);

export const canonicalHat = (x: bigint): bigint => x + ((x >> 63n) & QHat);
export function correctQ(r: bigint, q: bigint): bigint { return correct(r, q); }

// Precomputed roots from the Go core (Plantard constants, bit-reversed order).
const pRoots = [0n, 2783139825253419406n, 3911378489849582285n, 13739625824342667076n,
  4994613084452191226n, 16297715451121493485n, 4051950905875537496n, 4070360109897766091n,
  16360022090938337443n, 1260801841781336139n, 12347148887385238591n, 10108794226251210854n,
  4446540784799406064n, 2107078276361782921n, 11253043720455412487n, 10393881066195588874n,
  1753865598974529551n, 8200875624690353608n, 3075946716311312389n, 7243959789694319171n,
  15736952046595310287n, 11676164697241627020n, 10221969561304064888n, 17610057482526632308n,
  14775384477036034218n, 11997607818876581650n, 15850513722546204792n, 1617940859020368167n,
  13340419621597671200n, 14996773544331067353n, 14483582337489380100n, 14136608636715099242n];
const pInvRoots = [0n, 7983477412708759476n, 4707118249366884541n, 14535365583859969332n,
  14376383963811785526n, 14394793167834014121n, 2149028622588058132n, 13452130989257360391n,
  8052863007513962743n, 7193700353254139130n, 16339665797347768696n, 14000203288910145553n,
  8337949847458340763n, 6099595186324313026n, 17185942231928215478n, 2086721982771214174n,
  4310135436994452375n, 3963161736220171517n, 3449970529378484264n, 5106324452111880417n,
  16828803214689183450n, 2596230351163346825n, 6449136254832969967n, 3671359596673517399n,
  836686591182919309n, 8224774512405486729n, 6770579376467924597n, 2709792027114241330n,
  11202784284015232446n, 15370797357398239228n, 10245868449019198009n, 16692878474735022066n];
const hatRoots = [0n, 15309534452918227473n, 1441476195723759768n, 15473133325820291195n,
  6969354039420396171n, 8156019709824759973n, 6998183151042788213n, 4065494866158964331n,
  8315332943953142396n, 3801024337331293016n, 12475140448717527248n, 2641183489302420022n,
  1871746687454754416n, 4953568989795301330n, 1823101169147695433n, 8159293308964994983n,
  3815745638452354887n, 15496350592468193045n, 7040801783678316293n, 11541889832361780809n,
  6720234794016844547n, 7488226374682364421n, 4457846305279597834n, 15096133444985166152n,
  9330993326473681556n, 12272275702400135836n, 595693894531704885n, 2514763192429374614n,
  6299926103598993263n, 5686780160048809646n, 4859135961901600127n, 241382721893879515n];
const hatInvRoots = [0n, 16078040574103522320n, 2973610747889260422n, 17005267877985791849n,
  14381249207550587286n, 11448560922666763404n, 10290724363884791644n, 11477390034289155446n,
  10287450764744556634n, 16623642904561856184n, 13493175083914250287n, 16574997386254797201n,
  15805560584407131595n, 5971603624992024369n, 14645719736378258601n, 10131411129756409221n,
  18205361351815672102n, 13587608111807951490n, 12759963913660741971n, 12146817970110558354n,
  15931980881280177003n, 17851050179177846732n, 6174468371309415781n, 9115750747235870061n,
  3350610628724385465n, 13988897768429953783n, 10958517699027187196n, 11726509279692707070n,
  6904854241347770808n, 11405942290031235324n, 2950393481241358572n, 14630998435257196730n];

function forwardNTT(a: bigint[], roots: bigint[], q: bigint, firstScale: bigint): void {
  const len = a.length;
  for (let groups = 1; groups < 32; groups *= 2) {
    const half = Math.floor(len / (2 * groups));
    for (let i = 0; i < groups; i++) {
      const start = 2 * i * half;
      const twiddle = roots[groups + i];
      for (let j = start; j < start + half; j++) {
        let x = a[j];
        if (groups === 1 && firstScale !== 0n) x = mulConst(x, firstScale, q);
        const y = mulConst(a[j + half], twiddle, q);
        a[j] = correctQ(x + y - q, q);
        a[j + half] = correctQ(x - y, q);
      }
    }
  }
}

function inverseNTT(a: bigint[], roots: bigint[], q: bigint, lastScale: bigint): void {
  const len = a.length;
  for (let groups = 16; groups >= 1; groups /= 2) {
    const half = Math.floor(len / (2 * groups));
    for (let i = 0; i < groups; i++) {
      const start = 2 * i * half;
      const twiddle = roots[groups + i];
      for (let j = start; j < start + half; j++) {
        const x = a[j], y = a[j + half];
        let sum = correctQ(x + y - q, q);
        if (groups === 1) sum = mulConst(sum, lastScale, q);
        a[j] = sum;
        a[j + half] = mulConst(correctQ(x - y, q), twiddle, q);
      }
    }
  }
}

export function pNTT(a: bigint[]): void { forwardNTT(a, pRoots, P, 0n); }
export function pINTT(a: bigint[]): void { inverseNTT(a, pInvRoots, P, 17870283321658773263n); }
export function hatNTT(a: bigint[]): void { forwardNTT(a, hatRoots, QHat, 5855145954016288630n); }
export function hatINTT(a: bigint[]): void { inverseNTT(a, hatInvRoots, QHat, 1292252848315686915n); }

export function toCRT(a: Poly): CRT {
  const Q = new Array<bigint>(32);
  const Pp = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) {
    Q[i] = reduceQ0(a[i]);
    Pp[i] = mulConst(reduceP(a[i]), 12191446746712278813n, P);
  }
  return { Q0: Q, P: Pp };
}

export function roundToCRT(a: Poly): CRT {
  const Q = new Array<bigint>(32).fill(0n);
  const Pp = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) {
    Pp[i] = mulConst(reduceP(i64(a[i] * Q0)), 12191446746712278813n, P);
  }
  return { Q0: Q, P: Pp };
}

export function crtRound(a: CRT): Poly {
  const out = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) {
    const xp = a.P[i];
    const x0 = a.Q0[i];
    const delta = pProduct(xp, 1n) - x0 + P;
    out[i] = mulConst(mulConst(delta, 9157516120954838369n, P), 12191446746712278813n, P);
  }
  return out;
}

export function fromCRT(a: CRT): Poly {
  const out = crtRound(a);
  for (let i = 0; i < 32; i++) out[i] = i64(out[i] * Q0 + a.Q0[i]);
  return out;
}

export function crtAdd(a: CRT, b: CRT): CRT {
  const Q = new Array<bigint>(32), Pp = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) {
    Pp[i] = correctQ(a.P[i] + b.P[i] - P, P);
    Q[i] = correctQ(i64(a.Q0[i] + b.Q0[i]) - Q0, Q0);
  }
  return { Q0: Q, P: Pp };
}

export function crtSub(a: CRT, b: CRT): CRT {
  const Q = new Array<bigint>(32), Pp = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) {
    Pp[i] = correctQ(a.P[i] - b.P[i], P);
    Q[i] = correctQ(i64(a.Q0[i] - b.Q0[i]), Q0);
  }
  return { Q0: Q, P: Pp };
}

function mulQ0(a: bigint[], b: bigint[]): bigint[] {
  const coeff: bigint[] = new Array(64).fill(0n);
  for (let i = 0; i < 32; i++) {
    for (let j = 0; j < 32; j++) coeff[i + j] = i32(coeff[i + j] + i32(a[i] * b[j]));
  }
  const out = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) out[i] = reduceQ0(i64(i32(coeff[i]) - i32(coeff[i + 32])));
  return out;
}

export function crtMul(a: CRT, b: CRT): CRT {
  const Q = mulQ0(a.Q0, b.Q0);
  const coeff: bigint[] = new Array(64).fill(0n);
  for (let i = 0; i < 32; i++) for (let j = 0; j < 32; j++) coeff[i + j] = i64(coeff[i + j] + pProduct(a.P[i], b.P[j]));
  const Pp = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) Pp[i] = reduceP(i64(coeff[i] - coeff[i + 32]));
  return { Q0: Q, P: Pp };
}

export function crtMulNTT(a: CRT, b: CRT): CRT {
  const Q = mulQ0(a.Q0, b.Q0);
  const Pp = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) Pp[i] = pProduct(a.P[i], b.P[i]);
  return { Q0: Q, P: Pp };
}

export function crtDot(a: CRT[], b: CRT[]): CRT {
  let out: CRT = { Q0: new Array(32).fill(0n), P: new Array(32).fill(0n) };
  for (let i = 0; i < a.length; i++) out = crtAdd(out, crtMul(a[i], b[i]));
  return out;
}

export function crtDotNTT(a: CRT[], b: CRT[]): CRT {
  let out: CRT = { Q0: new Array(32).fill(0n), P: new Array(32).fill(0n) };
  for (let i = 0; i < a.length; i++) out = crtAdd(out, crtMulNTT(a[i], b[i]));
  return out;
}

export function polyMul(a: Poly, b: Poly): Poly {
  const coeff: bigint[] = new Array(64).fill(0n);
  for (let i = 0; i < 32; i++) for (let j = 0; j < 32; j++) coeff[i + j] = i64(coeff[i + j] + a[i] * b[j]);
  const out = new Array<bigint>(32);
  for (let i = 0; i < 32; i++) out[i] = i64(coeff[i] - coeff[i + 32]);
  return out;
}

export function polyAdd(a: Poly, b: Poly): Poly {
  return a.map((x, i) => i64(x + b[i]));
}

export function hatMul(a: Hat, b: Hat): Hat {
  const out = new Array<bigint>(128);
  for (let k = 0; k < 32; k++) {
    const coeff = new Array(7).fill(0n);
    for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) coeff[i + j] = i64(coeff[i + j] + hatProduct(a[4 * k + i], b[4 * k + j]));
    for (let i = 0; i < 3; i++) {
      const hi = mulConst(coeff[4 + i], hatRoots[16 + Math.floor(k / 2)], QHat);
      if (k % 2 === 0) coeff[i] = i64(coeff[i] + hi); else coeff[i] = i64(coeff[i] - hi);
    }
    for (let i = 0; i < 4; i++) out[4 * k + i] = hatReduceCoeff(coeff[i]);
  }
  return out;
}

export function hatReduce(a: Hat): void {
  for (let i = 0; i < 128; i++) a[i] = hatReduceCoeff(a[i]);
}

export function hatAdd(a: Hat, b: Hat): Hat {
  const out = new Array<bigint>(128);
  for (let i = 0; i < 128; i++) out[i] = hatReduceCoeff(a[i] + b[i]);
  return out;
}

export function hatSub(a: Hat, b: Hat): Hat {
  const out = new Array<bigint>(128);
  for (let i = 0; i < 128; i++) out[i] = hatReduceCoeff(a[i] - b[i]);
  return out;
}

export function hatRow(row: Hat[], x: Hat[], index: number, start: number): Hat {
  const out = x[index].slice();
  for (let i = start; i < row.length; i++) {
    const t = hatMul(row[i], x[i]);
    for (let j = 0; j < 128; j++) out[j] = i64(out[j] + t[j]);
  }
  hatReduce(out);
  return out;
}
export function hatB0(row: Hat[], x: Hat[], index: number): Hat { return hatRow(row, x, index, 7); }
export function hatB(row: Hat[], x: Hat[], index: number): Hat { return hatRow(row, x, 7 + index, 16); }

export function shortMul(a: Short, b: Short): Short {
  const coeff = new Array(256).fill(0);
  for (let i = 0; i < 128; i++) for (let j = 0; j < 128; j++) {
    coeff[i + j] = (coeff[i + j] + ((a[i] * b[j]) & 0xffff)) & 0xffff;
  }
  const out: number[] = new Array(128);
  for (let i = 0; i < 128; i++) {
    const v = (coeff[i] - coeff[i + 128]) & 0xffff;
    out[i] = v >= 32768 ? v - 65536 : v;
  }
  return out;
}
