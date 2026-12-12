import Qsv.Arith

namespace Qsv

def digitStepOps : List Op :=
  [.push [1], .split, .swap, .push [0], .cat, .bin2num, .dup, .push (numEnc 16), .div,
   .swap, .push (numEnc 16), .mod, .rot]

def baseW (X : Bytes) : List Nat := X.flatMap (fun b => [b.toNat / 16, b.toNat % 16])

theorem digitStep_correct (sha : Bytes → Bytes) (b : UInt8) (bs : Bytes) (st : Stack) :
    runOps sha digitStepOps ((b :: bs) :: st) =
      some (bs :: numEnc (b.toNat % 16) :: numEnc (b.toNat / 16) :: st) := by
  have hb := b.toNat_lt
  have h0 : topByte [b, 0] = 0 := by simp [topByte]
  have h16 : numDec (numEnc 16) = some 16 := numDec_numEnc 16
  have hbd : numDec [b, 0] = some b.toNat := by simp [numDec, h0, leToNat]
  have hbn : numDec (numEnc b.toNat) = some b.toNat := numDec_numEnc _
  simp [digitStepOps, runOps, stepOp, numDec_one, hbd, hbn, h16]

theorem digit_loop (sha : Bytes → Bytes) (X : Bytes) (st : Stack) :
    ∀ k, k ≤ X.length →
      runOps sha (List.replicate k digitStepOps).flatten (X :: st) =
        some (X.drop k :: ((baseW (X.take k)).reverse.map numEnc) ++ st) := by
  intro k
  induction k with
  | zero => intro _; simp [runOps, baseW]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hd : X.drop k = X[k] :: X.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
    have ht : X.take (k + 1) = X.take k ++ [X[k]] := by
      rw [List.take_add_one]
      simp [List.getElem?_eq_getElem (by omega : k < X.length)]
    rw [List.replicate_succ', List.flatten_append, runOps_append, h1]
    simp only [Option.bind_some, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append]
    have hb : baseW (X.take k ++ [X[k]]) = baseW (X.take k) ++ [X[k].toNat / 16, X[k].toNat % 16] := by
      simp only [baseW, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hd, digitStep_correct, ht, hb]
    simp

def pickOps (d : Nat) : List Op := if d = 1 then [.over] else [.push (numEnc d), .pick]

def sumOps (n m : Nat) : List Op := (List.range m).flatMap (fun i => pickOps (n - i) ++ [.add])

def nibbleOps : List Op :=
  [.dup, .push (numEnc 256), .div, .push (numEnc 16), .mod, .swap, .dup, .push (numEnc 16), .div,
   .push (numEnc 16), .mod, .swap, .push (numEnc 16), .mod]

theorem nibble_correct (sha : Bytes → Bytes) (cs : Nat) (st : Stack) :
    runOps sha nibbleOps (numEnc cs :: st) =
      some (numEnc (cs % 16) :: numEnc (cs / 16 % 16) :: numEnc (cs / 256 % 16) :: st) := by
  simp [nibbleOps, runOps, stepOp, numDec_numEnc]

theorem sum_take_succ' (L : List Nat) (m : Nat) (h : m < L.length) :
    (L.take (m + 1)).sum = (L.take m).sum + L[m] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem sum_phase (sha : Bytes → Bytes) (L : List Nat) (st : Stack) (acc : Nat) :
    ∀ m, m ≤ L.length →
      runOps sha (sumOps L.length m) (numEnc acc :: (L.reverse.map numEnc) ++ st) =
        some (numEnc (acc + (L.take m).sum) :: (L.reverse.map numEnc) ++ st) := by
  intro m
  induction m with
  | zero => intro _; simp [sumOps, runOps]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have hlt : m < L.length := by omega
    have hget : ∀ d, 1 ≤ d → d ≤ L.length →
        ((numEnc (acc + (L.take m).sum) :: (L.reverse.map numEnc)) ++ st)[d]? =
          (L[L.length - d]?).map numEnc := by
      intro d hd1 hd2
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [List.cons_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simp; omega)]
      rw [List.getElem?_map, List.getElem?_reverse (by omega)]
      have : L.length - (e + 1) = L.length - 1 - e := by omega
      rw [this]
    have e1 : sumOps L.length (m + 1) = sumOps L.length m ++ (pickOps (L.length - m) ++ [.add]) := by
      simp [sumOps, List.range_succ, List.flatMap_append]
    have hL : L.length - (L.length - m) = m := by omega
    have hLm : L[m]? = some L[m] := List.getElem?_eq_getElem hlt
    rw [e1, runOps_append, h1]
    simp only [Option.bind_some]
    have hpick : runOps sha (pickOps (L.length - m))
        (numEnc (acc + (L.take m).sum) :: (L.reverse.map numEnc) ++ st) =
        some (numEnc L[m] :: numEnc (acc + (L.take m).sum) :: (L.reverse.map numEnc) ++ st) := by
      by_cases hd : L.length - m = 1
      · have hge := hget 1 (by omega) (by omega)
        have hl1 : L.length - 1 = m := by omega
        rw [hl1, hLm] at hge
        have hne : (L.reverse.map numEnc ++ st) ≠ [] := by
          apply List.ne_nil_of_length_pos
          simp
          omega
        obtain ⟨b, r, hbr⟩ := List.exists_cons_of_ne_nil hne
        simp only [List.cons_append, hbr] at hge ⊢
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hge
        rw [pickOps, if_pos hd]
        simp [runOps, stepOp, hge]
      · have hge := hget (L.length - m) (by omega) (by omega)
        rw [hL, hLm] at hge
        rw [pickOps, if_neg hd]
        simp only [List.map_reverse, List.cons_append] at hge ⊢
        simp [runOps, stepOp, numDec_numEnc, hge]
    rw [runOps_append, hpick]
    simp [runOps, stepOp, numDec_numEnc, sum_take_succ' L m hlt, Nat.add_assoc]

def csumOf (msg : List Nat) : Nat := msg.foldl (fun a m => a + (15 - m)) 0

def csumDigits (msg : List Nat) : List Nat := (baseW (toByte 2 (csumOf msg * 16))).take 3

def wotsDigits (X : Bytes) : List Nat := baseW X ++ csumDigits (baseW X)

def digitsOps (n : Nat) : List Op :=
  (List.replicate n digitStepOps).flatten ++ ([.drop, .push (numEnc 0)] ++
    (sumOps (2 * n) (2 * n) ++ ([.push (numEnc (30 * n)), .swap, .sub] ++ nibbleOps)))

theorem length_baseW (X : Bytes) : (baseW X).length = 2 * X.length := by
  induction X with
  | nil => simp [baseW]
  | cons x xs ih => simp [baseW] at ih ⊢; omega

theorem baseW_lt (X : Bytes) : ∀ x ∈ baseW X, x < 16 := by
  intro x hx
  simp only [baseW, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨b, _, h | h⟩ := hx
  · have := b.toNat_lt; omega
  · omega

theorem sum_le_15 (L : List Nat) (h : ∀ x ∈ L, x < 16) : L.sum ≤ 15 * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem foldl_csum (L : List Nat) (h : ∀ x ∈ L, x < 16) (a : Nat) :
    L.foldl (fun a m => a + (15 - m)) a = a + (15 * L.length - L.sum) := by
  induction L generalizing a with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, y < 16 := fun y hy => h y (by simp [hy])
    have := sum_le_15 xs hxs
    rw [List.foldl_cons, ih hxs]
    simp only [List.sum_cons, List.length_cons]
    omega

theorem leFixed_two (v : Nat) : leFixed 2 v = [(v % 256).toUInt8, (v / 256 % 256).toUInt8] := rfl

theorem csumDigits_eq (msg : List Nat) (cs : Nat) (hcs : cs = csumOf msg) (hlt : cs < 4096) :
    csumDigits msg = [cs / 256 % 16, cs / 16 % 16, cs % 16] := by
  subst hcs
  have h8 : ∀ k : Nat, (k % 256).toUInt8.toNat = k % 256 := by intro k; simp [Nat.toUInt8]
  simp [csumDigits, toByte, leFixed_two, baseW, h8]
  omega

theorem digits_correct (sha : Bytes → Bytes) (X : Bytes) (st : Stack) (hn : 30 * X.length < 4096) :
    runOps sha (digitsOps X.length) (X :: st) =
      some (((wotsDigits X).reverse.map numEnc) ++ st) := by
  have hL : (baseW X).length = 2 * X.length := length_baseW X
  have hlt := baseW_lt X
  have hS := sum_le_15 (baseW X) hlt
  have hdrop : X.drop X.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
  have htake : X.take X.length = X := List.take_of_length_le (Nat.le_refl _)
  have hcs : csumOf (baseW X) = 30 * X.length - (baseW X).sum := by
    unfold csumOf
    rw [foldl_csum _ hlt, hL]
    omega
  have hcd := csumDigits_eq (baseW X) (30 * X.length - (baseW X).sum) hcs.symm (by omega)
  have e3 := sum_phase sha (baseW X) st 0 (baseW X).length (Nat.le_refl _)
  simp only [List.take_length, Nat.zero_add] at e3
  rw [hL] at e3
  have e4 : runOps sha [.push (numEnc (30 * X.length)), .swap, .sub]
      (numEnc (baseW X).sum :: ((baseW X).reverse.map numEnc ++ st)) =
      some (numEnc (30 * X.length - (baseW X).sum) :: ((baseW X).reverse.map numEnc ++ st)) := by
    have : (baseW X).sum ≤ 30 * X.length := by omega
    simp [runOps, stepOp, numDec_numEnc, this]
  have e2 : runOps sha [.drop, .push (numEnc 0)] ([] :: ((baseW X).reverse.map numEnc ++ st)) =
      some (numEnc 0 :: ((baseW X).reverse.map numEnc ++ st)) := by
    simp [runOps, stepOp]
  unfold digitsOps
  rw [runOps_append, digit_loop sha X st X.length (Nat.le_refl _), hdrop, htake]
  have hst : (([] : Bytes) :: (baseW X).reverse.map numEnc) ++ st =
      [] :: ((baseW X).reverse.map numEnc ++ st) := rfl
  simp only [Option.bind_some]
  rw [hst, runOps_append, e2]
  simp only [Option.bind_some]
  rw [runOps_append]
  simp only [List.cons_append] at e3
  rw [e3]
  simp only [Option.bind_some]
  rw [runOps_append, e4]
  simp only [Option.bind_some]
  rw [nibble_correct]
  rw [wotsDigits, hcd]
  simp

theorem digit_step_bytes_match_generator :
    digitStepOps.flatMap encOp =
      [0x51, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x60, 0x96, 0x7c, 0x60, 0x97, 0x7b] := by
  decide

theorem nibble_bytes_match_generator :
    nibbleOps.flatMap encOp =
      [0x76, 0x02, 0x00, 0x01, 0x96, 0x60, 0x97, 0x7c, 0x76, 0x60, 0x96, 0x60, 0x97, 0x7c,
       0x60, 0x97] := by
  decide

end Qsv
