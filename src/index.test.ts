import { describe, expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { lav128fs } from "./index";

const KAT = new URL("../test/vectors/lav-kats.rsp", import.meta.url);
const rsp = readFileSync(KAT, "utf8");
const records = rsp.trim().split(/\n\s*\n/).map((record) => {
  const fields: Record<string, string> = {};
  for (const line of record.split("\n")) {
    const i = line.indexOf("=");
    fields[line.slice(0, i).trim()] = line.slice(i + 1).trim();
  }
  return fields;
});
const hex = (s: string) => new Uint8Array(Buffer.from(s, "hex"));
const toHex = (b: Uint8Array) => Buffer.from(b).toString("hex");
function residues(value: string): Uint8Array {
  const words = value.split(/\s+/).map(Number);
  const out = new Uint8Array(words.length * 4);
  const view = new DataView(out.buffer);
  words.forEach((word, i) => view.setUint32(i * 4, word, true));
  return out;
}

describe("lav-ts KATs", () => {
  test("three C KAT records", () => {
    expect(records.length).toBe(3);
    for (const r of records) {
      const pk = lav128fs.publicKey(hex(r.param_seed), hex(r.key_seed));
      expect(toHex(pk)).toBe(toHex(residues(r["pk.t"])));
      const { output, proof } = lav128fs.prove(hex(r.param_seed), hex(r.key_seed), hex(r.msg), hex(r.eval_seed));
      expect(toHex(output)).toBe(toHex(residues(r.v)));
      expect(lav128fs.verify(hex(r.param_seed), pk, hex(r.msg), output, proof)).toBe(true);
    }
  }, 120000);
});
