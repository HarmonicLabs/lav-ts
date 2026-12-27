# @harmoniclabs/lav-ts

Pure-TypeScript implementation of **Lav128FS** — the experimental lattice VRF (LaV-128-FS, unaudited).

Direct TypeScript port of the vendored gouroboros / iqlusioninc `lav-go` core (0BSD/Apache/MIT).

```ts
import { lav128fs } from "@harmoniclabs/lav-ts";
const pk = lav128fs.publicKey(paramSeed, keySeed);
const { output, proof } = lav128fs.prove(paramSeed, keySeed, msg, evalSeed);
const ok = lav128fs.verify(paramSeed, pk, msg, output, proof);
```

Build: `bun run build` (tsc → `dist/`). Test: `bun test` (3 C KAT records, `test/vectors/lav-kats.rsp`).
