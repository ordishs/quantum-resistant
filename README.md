# Quantum-safe hybrid lock for BSV

A locking script for BSV that stays safe if ECDSA is broken. It needs no protocol change. It uses only opcodes that BSV already has.

**Status: research design, unreviewed.** No outside cryptographer has read it. Do not put coins in it that you cannot afford to lose.

Live demo and plain-English explanation: https://quantum.masa.gi

## The idea

A coin is locked with two checks. Both must pass.

1. A normal ECDSA signature check. It binds the spend to the transaction.
2. An SLH-DSA (FIPS 205, SHA2, n=16) signature check. The signed message is `M = SHA256(ECDSA signature + sighash byte)`.

An attacker who can forge ECDSA signatures can make a signature for a different transaction. That signature has a different hash. The attacker has no SLH-DSA signature for that hash, so the forged spend fails.

The SLH-DSA verifier is plain Script. The wallet keeps no per-signature state.

## Size

| Item | Size |
|---|---|
| Lock (in the coin) | 18.6 KB (smallest set) to 77.9 KB (standard set) |
| Spend (unlocking script) | 3.9 KB to 8.5 KB |
| Check time | about 20 ms in the test engine |

The reduced sets are not NIST parameter sets. See `REVIEW_BRIEF.md` for the open security questions.

## Mainnet test

On 13 December 2026 we locked and then spent 0.05 BSV with the smallest lock, on mainnet.

- Lock: [`8aeb74af…5147`](https://whatsonchain.com/tx/8aeb74af6f695e34e07822d86d47c9612929ed7e531e728930ca9b2205115147), 18,807 bytes
- Spend: [`cac087ef…59ab`](https://whatsonchain.com/tx/cac087efcd8c751fc63df38bcc2757b08fa3b41f468f2625bd5b64f9600759ab), 3,865 bytes

One successful test shows the script runs on a real node. It does not show that the design is secure.

## What is verified

- The script accepts every NIST ACVP sample it can express (30 verify, 32 sign, 20 keygen) and rejects every invalid one. These are samples, not the full NIST validation set.
- Teranode's script engine (BDK v1.4.0) accepts honest spends for three parameter sets. It rejects five attacks on each: changed amount, reused SLH-DSA signature, attacker's own SLH-DSA key, wrong ECDSA key, one flipped bit.
- Lean 4 proofs of the data-dependent gadgets and of the hybrid reduction. The proofs are kernel-checked, contain no `sorry`, and use standard axioms only.

## What is not verified

- The whole script is not proven equal to FIPS 205 verification. Some parts are tested but not proven.
- The Lean proofs assume that SLH-DSA and SHA-256 are secure. They say nothing about that security.
- Mainnet policy limits for script size may differ from the limits in the test engines.

The full list is in [`REVIEW_BRIEF.md`](REVIEW_BRIEF.md). That file also lists the questions that need a cryptographer.

## Repository layout

| Path | Contents |
|---|---|
| `gen.go`, `gen2.go` | Generator for the SLH-DSA verifier script |
| `slhsign.go` | Reference SLH-DSA signer |
| `hybrid.go` | Hybrid lock, key derivation, unlocking script |
| `*_test.go` | NIST vector tests, gadget byte tests, hybrid tests, size measurements |
| `bdkcheck/` | Tests against Teranode's script engine (BDK) |
| `bdkcheck/cmd/xfer/` | Tool used for the mainnet test: `init`, `fund`, `sign`, `spend` |
| `lean/` | Lean 4 proofs. Build with `lake build` |
| `web/` | Browser demo. Single file, runs offline |
| `REVIEW_BRIEF.md` | Review checklist for outside reviewers |

## Build and test

Go tests (root module):

```
go test ./...
```

Tests against the Teranode engine. This module needs the native BDK library:

```
cd bdkcheck && go test ./...
```

Lean proofs:

```
cd lean && lake build
```

Browser demo. `index.html` is generated from `web/src/`:

```
cd web
node build.js
node run_tests.js
```

## Using the library

```go
p := qsv.NewParams("d1", 12, 1, 11, 14)
keys, _ := qsv.DeriveKeys(p, seed, 0)
```

`HybridLock` builds the locking script from the public key hash and the SLH-DSA public seed and root. `HybridUnlock` builds the unlocking script from the two signatures and the public key. Read `hybrid.go` and `hybrid_test.go` for a full example.

## Reviews and feedback

Reviews are welcome, above all from cryptographers. Start with `REVIEW_BRIEF.md`. Open an issue for any finding.

## Licence

[MIT](LICENSE.md)
