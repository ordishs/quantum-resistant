import Qsv.Machine

namespace Qsv

def splitOne : List Op := [.push [1], .split]

def swapCat : List Op := [.swap, .cat]

def reverseOps (n : Nat) : List Op :=
  (List.replicate (n - 1) splitOne).flatten ++ (List.replicate (n - 1) swapCat).flatten

def single (b : UInt8) : Bytes := [b]

theorem numDec_one : numDec [1] = some 1 := by decide

theorem split_phase (sha : Bytes → Bytes) (B : Bytes) (acc : Stack) :
    ∀ j, j < B.length →
      runOps sha (List.replicate j splitOne).flatten (B :: acc) =
        some (B.drop j :: (B.take j).reverse.map single ++ acc) := by
  intro j
  induction j with
  | zero => intro _; simp [runOps]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    rw [List.replicate_succ', List.flatten_append, runOps_append, h1]
    have hd : B.drop j = B[j] :: B.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    have ht : B.take (j + 1) = B.take j ++ [B[j]] := by
      rw [List.take_add_one]
      simp [List.getElem?_eq_getElem (by omega : j < B.length)]
    have hrev : (B.take (j + 1)).reverse = B[j] :: (B.take j).reverse := by
      rw [ht]; simp
    rw [hrev, hd]
    simp [splitOne, runOps, stepOp, numDec_one, single]
    refine ⟨by omega, ?_⟩
    rw [hd]
    rfl

theorem cat_phase (sha : Bytes → Bytes) (B : Bytes) (acc : Stack) :
    ∀ j, j ≤ B.length →
      runOps sha (List.replicate j swapCat).flatten
          ((B.drop j).reverse :: (B.take j).reverse.map single ++ acc) =
        some (B.reverse :: acc) := by
  intro j
  induction j with
  | zero => intro _; simp [runOps]
  | succ j ih =>
    intro hj
    have hd : B.drop j = B[j] :: B.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    have ht : B.take (j + 1) = B.take j ++ [B[j]] := by
      rw [List.take_add_one]
      simp [List.getElem?_eq_getElem (by omega : j < B.length)]
    have hrev : (B.take (j + 1)).reverse = B[j] :: (B.take j).reverse := by
      rw [ht]; simp
    have e := ih (by omega)
    have hdr : (B.drop j).reverse = (B.drop (j + 1)).reverse ++ [B[j]] := by
      rw [hd, List.reverse_cons]
    rw [hdr] at e
    rw [List.replicate_succ, List.flatten_cons, runOps_append, hrev]
    simp [swapCat, runOps, stepOp, single]
    simpa [swapCat] using e

theorem reverse_correct (sha : Bytes → Bytes) (B : Bytes) (acc : Stack) (hB : 1 ≤ B.length) :
    runOps sha (reverseOps B.length) (B :: acc) = some (B.reverse :: acc) := by
  unfold reverseOps
  rw [runOps_append, split_phase sha B acc (B.length - 1) (by omega)]
  have h1 : (B.drop (B.length - 1)).length = 1 := by simp; omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
  have hr : (B.drop (B.length - 1)).reverse = B.drop (B.length - 1) := by rw [ha]; rfl
  have := cat_phase sha B acc (B.length - 1) (by omega)
  rw [hr] at this
  simpa using this

def beVal (B : Bytes) : Nat := leToNat B.reverse

def leFixed : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, v => (v % 256).toUInt8 :: leFixed w (v / 256)

def toByte (w v : Nat) : Bytes := (leFixed w v).reverse

def beToNumOps (n : Nat) : List Op := reverseOps n ++ [.push [0], .cat, .bin2num]

def numToBeOps (w : Nat) : List Op := [.push (numEnc w), .num2bin] ++ reverseOps w

theorem leToNat_append_replicate_zero (m : Bytes) (k : Nat) :
    leToNat (m ++ List.replicate k 0) = leToNat m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, leToNat_append_zero]
    exact ih

theorem leToNat_lt (l : Bytes) : leToNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [leToNat]
  | cons x xs ih =>
    have hx := x.toNat_lt
    simp only [leToNat, List.length_cons, Nat.pow_succ]
    omega

theorem leFixed_length (w v : Nat) : (leFixed w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [leFixed, ih]

theorem leToNat_leFixed (w v : Nat) : leToNat (leFixed w v) = v % 256 ^ w := by
  induction w generalizing v with
  | zero => simp [leFixed, leToNat, Nat.mod_one]
  | succ w ih =>
    have : ((v % 256).toUInt8).toNat = v % 256 := by simp [Nat.toUInt8]
    simp only [leFixed, leToNat, this, ih, Nat.pow_succ']
    have h2 : v % (256 * 256 ^ w) = v % 256 + 256 * (v / 256 % 256 ^ w) := Nat.mod_mul
    omega

theorem leToNat_inj (a b : Bytes) (hl : a.length = b.length) (h : leToNat a = leToNat b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [leToNat] at h
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      have e1 : x.toNat = y.toNat := by omega
      have e2 : leToNat xs = leToNat ys := by omega
      have := ih ys (by simpa using hl) e2
      simp [UInt8.toNat_inj.mp e1, this]

theorem beToNum_correct (sha : Bytes → Bytes) (B : Bytes) (acc : Stack) (hB : 1 ≤ B.length) :
    runOps sha (beToNumOps B.length) (B :: acc) = some (numEnc (beVal B) :: acc) := by
  unfold beToNumOps
  rw [runOps_append, reverse_correct sha B acc hB]
  have ht : topByte (B.reverse ++ [0]) = 0 := by simp [topByte]
  simp [runOps, stepOp, numDec, ht, leToNat_append_zero, beVal]

theorem numToBe_correct (sha : Bytes → Bytes) (v w : Nat) (acc : Stack) (hw : 1 ≤ w)
    (hfit : (numEnc v).length ≤ w) :
    runOps sha (numToBeOps w) (numEnc v :: acc) = some (toByte w v :: acc) := by
  have hv : v < 256 ^ w := by
    have h1 : leToNat (numEnc v) = v := by
      have := numDec_numEnc v
      unfold numDec at this
      split at this <;> simp_all
    have h2 := leToNat_lt (numEnc v)
    have h3 : 256 ^ (numEnc v).length ≤ 256 ^ w := Nat.pow_le_pow_right (by omega) hfit
    omega
  have hP : (numEnc v ++ List.replicate (w - (numEnc v).length) 0) = leFixed w v := by
    apply leToNat_inj
    · simp [leFixed_length]; omega
    · rw [leToNat_append_replicate_zero, leToNat_leFixed, Nat.mod_eq_of_lt hv]
      have := numDec_numEnc v
      unfold numDec at this
      split at this <;> simp_all
  have step1 : runOps sha [.push (numEnc w), .num2bin] (numEnc v :: acc) = some (leFixed w v :: acc) := by
    simp [runOps, stepOp, numDec_numEnc, hfit, hP]
  unfold numToBeOps
  rw [runOps_append, step1]
  simp only [Option.bind_some]
  have := reverse_correct sha (leFixed w v) acc (by rw [leFixed_length]; exact hw)
  rw [leFixed_length] at this
  simpa [toByte] using this

theorem divConst_correct (sha : Bytes → Bytes) (a c : Nat) (hc : c ≠ 0) (acc : Stack) :
    runOps sha [.push (numEnc c), .div] (numEnc a :: acc) = some (numEnc (a / c) :: acc) := by
  simp [runOps, stepOp, numDec_numEnc, hc]

theorem modConst_correct (sha : Bytes → Bytes) (a c : Nat) (hc : c ≠ 0) (acc : Stack) :
    runOps sha [.push (numEnc c), .mod] (numEnc a :: acc) = some (numEnc (a % c) :: acc) := by
  simp [runOps, stepOp, numDec_numEnc, hc]

end Qsv
