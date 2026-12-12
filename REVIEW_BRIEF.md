# Review brief: hybrid ECDSA + SLH-DSA lock for BSV

Status: unreviewed design. No outside cryptographer has read it. This page lists what to check.

## The design in one paragraph

A coin is locked with two checks. The first is a normal ECDSA signature check that binds the spend to the transaction. The second checks an SLH-DSA (FIPS 205, SHA2, n=16) signature over M = SHA256(ECDSA signature including the sighash byte). Both must pass. The SLH-DSA verifier is written in plain Script with no new opcodes. The lock is 18.6 KB to 77.9 KB depending on the parameter set. The wallet keeps no per-signature state.

## What is verified today

- The script accepts every NIST ACVP sample vector it can express, and rejects every invalid one. That is 30 verify, 32 sign and 20 keygen cases, using circl's copy of the NIST samples. These are samples, not the full NIST validation set.
- Teranode's own script engine (BDK v1.4.0) accepts honest spends for three parameter sets, in consensus and policy mode. It rejects five attacks on each: changed amount, reused SLH-DSA signature, attacker's own SLH-DSA key, wrong ECDSA key, one flipped bit.
- Lean 4 proofs, kernel-checked, no `sorry`, standard axioms only:
  - The 15-block hash chain computes the FIPS 205 chain function for every digit value.
  - Byte reversal, big-endian to number conversion, number to big-endian conversion, and divide/modulo index extraction are correct.
  - The WOTS digit and checksum extraction equals the FIPS 205 definition (shift, two bytes, base-16 digits).
  - The left/right Merkle swap gives node||sibling or sibling||node by the parity of the index bit.
  - The hybrid reduction (below).
- A Go test pins the exact bytes of each proven gadget to the bytes in the real locks, with the expected occurrence counts.

## What is NOT verified

- The whole script is not proven equal to FIPS 205 verification. Message hashing, the address and prefix builders, FORS root compression and the final root compare are tested, not proven. The stack bookkeeping of the generator is tested, not proven.
- Lean says nothing about the security of SLH-DSA or SHA-256. The Lean reduction assumes them.
- FORS index extraction is proven against the closed form `(M / 2^(8L-(i+1)a)) mod 2^a`. The equivalence of that form with FIPS 205 Algorithm 4 is not mechanised.
- The number conversion proof assumes the script's NUM2BIN does not fail, meaning the value fits its field. The real locks ran without failure in every test. It is not proven for all inputs. For 128f the tree index uses 63 bits in an 8-byte field, which is exactly the boundary.
- The lock was measured on the go-sdk interpreter and BDK. Mainnet policy limits for script size and number length may differ.

## The hybrid reduction (Lean, `lean/Qsv/Hybrid.lean`)

If a spend of a transaction the owner never signed is accepted, at least one of these events happened:

1. An SLH-DSA forgery on a message the owner did not sign.
2. A SHA-256 collision.
3. A collision of the sighash function on two different transactions.
4. An honest ECDSA signature also verifies for a different sighash.

This holds with no assumption that ECDSA is secure. Second theorem: if SLH-DSA is broken instead, a spend needs an ECDSA forgery or a sighash collision. So the lock is secure if either primitive holds, as intended.

## Questions only a cryptographer can answer

1. **Parameter strength.** The reduced sets (2×8 and 1×12 hypertree layers, FORS a=11 or 12, k=14) are not NIST sets. My rough formula is `bits = h - 8 + k(a-1)`, assuming at most 256 signatures per key and at most 2 uses per leaf. Is the formula sound? What is the real security level, and what signature count per key is safe?
2. **Key reuse.** One key is derived per coin index. What happens if a wallet reuses an address, so one key signs many spends?
3. **Message choice.** Signing SHA256(ECDSA signature) means the SLH-DSA message depends on a malleable value. ECDSA signatures can be re-encoded (high-S). Does that open any attack? Does the choice of sighash flag matter?
4. **Deterministic signing.** The signer uses the public seed as the randomiser (the FIPS 205 deterministic variant). Is fault-injection risk acceptable for a wallet?
5. **Mempool window.** The ECDSA public key is revealed when a spend is broadcast. A quantum attacker can then compute the private key. Confirm that the SLH-DSA check stops a replacement spend, including with a miner who sees the first spend.
6. **Seed derivation.** The demo uses HMAC-SHA256 labels, not BIP32. The ECDSA key and the SLH-DSA seeds come from separate branches of one master seed. Review the branch separation.
7. **Script limits.** Any consensus or policy limit that a 78 KB or 19 KB lock, or a 4 KB to 8 KB unlocking script, could hit on mainnet.

## Where to look

- Generator: `gen.go`, `gen2.go`. Reference signer: `slhsign.go`. Hybrid lock: `hybrid.go`.
- Tests: `acvp_test.go`, `chainbytes_test.go`, `hybrid_test.go`, `bdkcheck/`.
- Proofs: `lean/Qsv/*.lean`. Build with `lake build` in `lean/`.
- Demo and plain-English explanation: `web/index.html`.
