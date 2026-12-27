// Lav128FS experimental lattice VRF — direct TypeScript port of the vendored
// gouroboros/iqlusioninc lav-go core (0BSD/Apache/MIT).

import {
  SeedSize, OutputSize, VerifyingKeySize, newPublicParams, newProvingKey,
  prove, verify, encodeProof, decodeProof, encodePoly, decodePoly,
  PublicParams, ProvingKey, VerifyingKey, RawProof,
} from "./core/proof";
import type { Poly } from "./core/ring";

export {
  SeedSize, OutputSize, VerifyingKeySize, encodeProof, decodeProof,
  encodePoly, decodePoly,
};

const hexToBytes = (s: string): Uint8Array => {
  const clean = s.trim();
  return new Uint8Array(Buffer.from(clean, "hex"));
};

const ppCache = new Map<string, PublicParams>();
export const publicParams = (paramSeed: Uint8Array): PublicParams => {
  if (paramSeed.length !== 32) throw new Error("LaV paramSeed must be 32 bytes");
  const key = Buffer.from(paramSeed).toString("hex");
  let pp = ppCache.get(key);
  if (!pp) {
    pp = newPublicParams(paramSeed);
    ppCache.set(key, pp);
  }
  return pp;
};

export const publicKeyBytes = (paramSeed: Uint8Array, keySeed: Uint8Array): Uint8Array => {
  const pp = publicParams(paramSeed);
  const sk = newProvingKey(pp, keySeed);
  const out = new Uint8Array(VerifyingKeySize);
  for (let i = 0; i < 48; i++) out.set(encodePoly(sk.vk.t[i]), i * 128);
  return out;
};

export const proveBytes = (
  paramSeed: Uint8Array, keySeed: Uint8Array, msg: Uint8Array, coins: Uint8Array,
): { output: Uint8Array; proof: Uint8Array } => {
  const pp = publicParams(paramSeed);
  const sk = newProvingKey(pp, keySeed);
  const { value, raw } = prove(sk, msg, coins, pp.data.a);
  return { output: encodePoly(value), proof: encodeProof(raw) };
};

export const verifyBytes = (
  paramSeed: Uint8Array, vkBytes: Uint8Array, msg: Uint8Array,
  outputBytes: Uint8Array, proofBytes: Uint8Array,
): boolean => {
  if (vkBytes.length !== VerifyingKeySize || outputBytes.length !== OutputSize) return false;
  const pp = publicParams(paramSeed);
  const t: Poly[] = [];
  for (let i = 0; i < 48; i++) {
    const p = decodePoly(vkBytes.subarray(i * 128, i * 128 + 128));
    if (!p) return false;
    t.push(p);
  }
  const vk: VerifyingKey = { pp, t };
  const value = decodePoly(outputBytes);
  if (!value) return false;
  const raw = decodeProof(proofBytes);
  if (!raw) return false;
  try { return verify(vk, msg, value, raw); } catch { return false; }
};

export const lav128fs = {
  algId: 0xF202,
  seedSize: 32,
  outputSize: 128,
  publicKeySize: 6144,
  publicKey: publicKeyBytes,
  prove: proveBytes,
  verify: verifyBytes,
};

export { hexToBytes };
