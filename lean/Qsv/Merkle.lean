import Qsv.Arith

namespace Qsv

def condSwapInstrs (d shift : Nat) : List Instr :=
  [.op (.push (numEnc d)), .op .pick] ++
    (if shift = 0 then [] else [.op (.push (numEnc (2 ^ shift))), .op .div]) ++
    [.op (.push (numEnc 2)), .op .mod, .ite [.swap]]

theorem castBool_numEnc_bit (b : Nat) (hb : b < 2) : castBool (numEnc b) = decide (b = 1) := by
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl <;> decide

theorem condSwap_correct (sha : Bytes → Bytes) (sib node : Bytes) (mid : Stack) (idx shift : Nat)
    (rest : Stack) :
    runInstrs sha (condSwapInstrs (mid.length + 2) shift)
        (sib :: node :: mid ++ numEnc idx :: rest) =
      some ((if idx / 2 ^ shift % 2 = 1 then node :: sib :: mid else sib :: node :: mid) ++
        numEnc idx :: rest) := by
  have hget : ((sib :: node :: mid) ++ numEnc idx :: rest)[mid.length + 2]? = some (numEnc idx) := by
    simp [List.getElem?_append_right]
  have hbit : idx / 2 ^ shift % 2 < 2 := Nat.mod_lt _ (by omega)
  have hc := castBool_numEnc_bit _ hbit
  have h1 : castBool (numEnc 1) = true := by decide
  have hpow : 2 ^ shift ≠ 0 := by
    have := Nat.two_pow_pos shift
    omega
  by_cases hs : shift = 0
  · subst hs
    have hc0 : castBool (numEnc (idx % 2)) = decide (idx % 2 = 1) :=
      castBool_numEnc_bit _ (Nat.mod_lt _ (by omega))
    by_cases hb : idx % 2 = 1
    · simp [condSwapInstrs, runInstrs, runOps, stepOp, numDec_numEnc, hget, hb, hc0, h1]
    · simp [condSwapInstrs, runInstrs, runOps, stepOp, numDec_numEnc, hget, hb, hc0]
  · by_cases hb : idx / 2 ^ shift % 2 = 1
    · simp [condSwapInstrs, runInstrs, runOps, stepOp, numDec_numEnc, hget, hb, hc, hs, hpow, h1]
    · simp [condSwapInstrs, runInstrs, runOps, stepOp, numDec_numEnc, hget, hb, hc, hs, hpow]

theorem merkle_step_correct (sha : Bytes → Bytes) (sib node : Bytes) (mid : Stack) (idx shift : Nat)
    (rest : Stack) :
    runInstrs sha (condSwapInstrs (mid.length + 2) shift ++ [.op .cat])
        (sib :: node :: mid ++ numEnc idx :: rest) =
      some ((if idx / 2 ^ shift % 2 = 0 then node ++ sib else sib ++ node) ::
        mid ++ numEnc idx :: rest) := by
  rw [runInstrs_append, condSwap_correct]
  by_cases h : idx / 2 ^ shift % 2 = 1
  · have h0 : ¬ idx / 2 ^ shift % 2 = 0 := by omega
    simp [h, h0, runInstrs, stepOp]
  · have h0 : idx / 2 ^ shift % 2 = 0 := by omega
    simp [h, h0, runInstrs, stepOp]

def extractOps (shift bitsPow : Nat) : List Op :=
  (if shift = 0 then [] else [.push (numEnc (2 ^ shift)), .div]) ++ [.push (numEnc bitsPow), .mod]

theorem extract_correct (sha : Bytes → Bytes) (a shift a' : Nat) (st : Stack) :
    runOps sha (extractOps shift (2 ^ a')) (numEnc a :: st) =
      some (numEnc (a / 2 ^ shift % 2 ^ a') :: st) := by
  have hp : 2 ^ shift ≠ 0 := by
    have := Nat.two_pow_pos shift
    omega
  have hq : 2 ^ a' ≠ 0 := by
    have := Nat.two_pow_pos a'
    omega
  by_cases hs : shift = 0
  · subst hs
    simp [extractOps, runOps, stepOp, numDec_numEnc, hq]
  · simp [extractOps, runOps, stepOp, numDec_numEnc, hs, hp, hq]

theorem digestIndex_correct (sha : Bytes → Bytes) (B : Bytes) (k : Nat) (acc : Stack)
    (hB : 1 ≤ B.length) :
    runOps sha (beToNumOps B.length ++ [.push (numEnc (2 ^ k)), .mod]) (B :: acc) =
      some (numEnc (beVal B % 2 ^ k) :: acc) := by
  have hq : 2 ^ k ≠ 0 := by
    have := Nat.two_pow_pos k
    omega
  rw [runOps_append, beToNum_correct sha B acc hB]
  simp [runOps, stepOp, numDec_numEnc, hq]

theorem swap_bytes_match_generator :
    encode [.op (.push (numEnc 2)), .op .mod, .ite [.swap]] = [0x52, 0x97, 0x63, 0x7c, 0x68] := by
  decide

end Qsv
