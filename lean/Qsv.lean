namespace Qsv

abbrev Bytes := List UInt8

abbrev Stack := List Bytes

def numEnc (k : Nat) : Bytes := if k = 0 then [] else [k.toUInt8]

def numDec : Bytes → Option Nat
  | [] => some 0
  | [b] => if b.toNat < 128 then some b.toNat else none
  | _ => none

def castBool (b : Bytes) : Bool := !(b.all (· == 0))

inductive Op where
  | push (b : Bytes)
  | over
  | lte
  | pick
  | cat
  | swap
  | sha256
  | split
  | drop

inductive Instr where
  | op (o : Op)
  | ite (body : List Op)

def stepOp (sha : Bytes → Bytes) : Op → Stack → Option Stack
  | .push b, st => some (b :: st)
  | .over, a :: b :: r => some (b :: a :: b :: r)
  | .lte, bb :: aa :: r => do
      let x ← numDec aa
      let y ← numDec bb
      some ((if x ≤ y then [1] else []) :: r)
  | .pick, n :: r => do
      let k ← numDec n
      let v ← r[k]?
      some (v :: r)
  | .cat, b :: a :: r => some ((a ++ b) :: r)
  | .swap, a :: b :: r => some (b :: a :: r)
  | .sha256, a :: r => some (sha a :: r)
  | .split, n :: a :: r => do
      let k ← numDec n
      if k ≤ a.length then some (a.drop k :: a.take k :: r) else none
  | .drop, _ :: r => some r
  | _, _ => none

def runOps (sha : Bytes → Bytes) : List Op → Stack → Option Stack
  | [], st => some st
  | o :: os, st => do
      let st' ← stepOp sha o st
      runOps sha os st'

def runInstrs (sha : Bytes → Bytes) : List Instr → Stack → Option Stack
  | [], st => some st
  | .op o :: is, st => do
      let st' ← stepOp sha o st
      runInstrs sha is st'
  | .ite body :: is, c :: st => do
      let st' ← if castBool c then runOps sha body st else some st
      runInstrs sha is st'
  | .ite _ :: _, [] => none

def hashStep (sha : Bytes → Bytes) (Pc : Bytes) (s : Nat) (x : Bytes) : Bytes :=
  (sha (Pc ++ [s.toUInt8] ++ x)).take 16

def chainBody (s : Nat) : List Op :=
  [.push [2], .pick, .push [s.toUInt8], .cat, .swap, .cat, .sha256, .push [16], .split, .drop]

def chainBlock (s : Nat) : List Instr :=
  [.op .over, .op (.push (numEnc s)), .op .lte, .ite (chainBody s)]

def chainBlocksFrom : Nat → Nat → List Instr
  | _, 0 => []
  | s, n + 1 => chainBlock s ++ chainBlocksFrom (s + 1) n

def chainBlocks : List Instr := chainBlocksFrom 0 15

def chainFrom (F : Nat → Bytes → Bytes) : Nat → Nat → Bytes → Bytes
  | _, 0, x => x
  | j, n + 1, x => chainFrom F (j + 1) n (F j x)

theorem numDec_numEnc (k : Nat) (hk : k < 128) : numDec (numEnc k) = some k := by
  unfold numEnc numDec
  by_cases h0 : k = 0
  · simp [h0]
  · have : k.toUInt8.toNat = k := by simp [Nat.toUInt8]; omega
    simp [h0, this, hk]

theorem runInstrs_append (sha : Bytes → Bytes) (a b : List Instr) (st : Stack) :
    runInstrs sha (a ++ b) st = (runInstrs sha a st).bind (runInstrs sha b) := by
  induction a generalizing st with
  | nil => simp [runInstrs]
  | cons i is ih =>
    cases i with
    | op o =>
      simp only [List.cons_append, runInstrs]
      cases stepOp sha o st <;> simp [ih]
    | ite body =>
      cases st with
      | nil => simp [runInstrs]
      | cons c r =>
        simp only [List.cons_append, runInstrs]
        by_cases hc : castBool c = true
        · simp only [hc, ite_true]
          cases runOps sha body r <;> simp [ih]
        · simp [hc, ih]

theorem block_correct (sha : Bytes → Bytes) (hsha : ∀ b, 16 ≤ (sha b).length)
    (s d : Nat) (hs : s < 128) (hd : d < 128) (x Pc : Bytes) (rest : Stack) :
    runInstrs sha (chainBlock s) (x :: numEnc d :: Pc :: rest) =
      some ((if d ≤ s then hashStep sha Pc s x else x) :: numEnc d :: Pc :: rest) := by
  have hdd := numDec_numEnc d hd
  have hss := numDec_numEnc s hs
  have h2 : numDec [2] = some 2 := by decide
  have h16 : numDec [16] = some 16 := by decide
  have hlen := hsha (Pc ++ UInt8.ofNat s :: x)
  have hn : castBool [] = false := by decide
  by_cases h : d ≤ s
  · have hc : castBool [1] = true := by decide
    simp [chainBlock, chainBody, runInstrs, runOps, stepOp, hdd, hss, h2, h16, hlen, h, hc, hashStep]
    done
  · simp [chainBlock, chainBody, runInstrs, runOps, stepOp, hdd, hss, h2, h16, h, hn]
    done

theorem blocks_correct (sha : Bytes → Bytes) (hsha : ∀ b, 16 ≤ (sha b).length)
    (d : Nat) (hd : d < 128) (Pc : Bytes) (rest : Stack) :
    ∀ (n s : Nat) (x : Bytes), s + n ≤ 15 →
      runInstrs sha (chainBlocksFrom s n) (x :: numEnc d :: Pc :: rest) =
        some (chainFrom (hashStep sha Pc) (max d s) (s + n - max d s) x :: numEnc d :: Pc :: rest) := by
  intro n
  induction n with
  | zero =>
    intro s x _
    have e : s + 0 - max d s = 0 := by omega
    rw [e]
    simp [chainBlocksFrom, runInstrs, chainFrom]
  | succ n ih =>
    intro s x hle
    rw [chainBlocksFrom, runInstrs_append, block_correct sha hsha s d (by omega) hd x Pc rest]
    by_cases h : d ≤ s
    · simp only [h, ite_true, Option.bind_some]
      rw [ih (s + 1) _ (by omega)]
      have e1 : max d (s + 1) = s + 1 := by omega
      have e2 : max d s = s := by omega
      have e3 : s + 1 + n - (s + 1) = n := by omega
      have e4 : s + (n + 1) - s = n + 1 := by omega
      rw [e1, e2, e3, e4]
      rfl
    · simp only [h, ite_false, Option.bind_some]
      rw [ih (s + 1) _ (by omega)]
      have e1 : max d (s + 1) = d := by omega
      have e2 : max d s = d := by omega
      have e3 : s + 1 + n - d = s + (n + 1) - d := by omega
      rw [e1, e2, e3]

theorem chain_correct (sha : Bytes → Bytes) (hsha : ∀ b, 16 ≤ (sha b).length)
    (d : Nat) (hd : d < 128) (Pc x : Bytes) (rest : Stack) :
    runInstrs sha chainBlocks (x :: numEnc d :: Pc :: rest) =
      some (chainFrom (hashStep sha Pc) d (15 - d) x :: numEnc d :: Pc :: rest) := by
  have := blocks_correct sha hsha d hd Pc rest 15 0 x (by omega)
  have e1 : max d 0 = d := by omega
  have e2 : 0 + 15 - d = 15 - d := by omega
  rw [e1, e2] at this
  exact this

def encPush : Bytes → Bytes
  | [] => [0x00]
  | [b] => if 1 ≤ b.toNat ∧ b.toNat ≤ 16 then [0x50 + b] else [0x01, b]
  | b => b.length.toUInt8 :: b

def encOp : Op → Bytes
  | .push b => encPush b
  | .over => [0x78]
  | .lte => [0xa1]
  | .pick => [0x79]
  | .cat => [0x7e]
  | .swap => [0x7c]
  | .sha256 => [0xa8]
  | .split => [0x7f]
  | .drop => [0x75]

def encInstr : Instr → Bytes
  | .op o => encOp o
  | .ite body => [0x63] ++ body.flatMap encOp ++ [0x68]

def encode (is : List Instr) : Bytes := is.flatMap encInstr

theorem chain_bytes_match_generator :
    encode chainBlocks = [
    0x78, 0x00, 0xa1, 0x63, 0x52, 0x79, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68,
    0x78, 0x51, 0xa1, 0x63, 0x52, 0x79, 0x51, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78,
    0x52, 0xa1, 0x63, 0x52, 0x79, 0x52, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x53,
    0xa1, 0x63, 0x52, 0x79, 0x53, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x54, 0xa1,
    0x63, 0x52, 0x79, 0x54, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x55, 0xa1, 0x63,
    0x52, 0x79, 0x55, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x56, 0xa1, 0x63, 0x52,
    0x79, 0x56, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x57, 0xa1, 0x63, 0x52, 0x79,
    0x57, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x58, 0xa1, 0x63, 0x52, 0x79, 0x58,
    0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x59, 0xa1, 0x63, 0x52, 0x79, 0x59, 0x7e,
    0x7c, 0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x5a, 0xa1, 0x63, 0x52, 0x79, 0x5a, 0x7e, 0x7c,
    0x7e, 0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x5b, 0xa1, 0x63, 0x52, 0x79, 0x5b, 0x7e, 0x7c, 0x7e,
    0xa8, 0x60, 0x7f, 0x75, 0x68, 0x78, 0x5c, 0xa1, 0x63, 0x52, 0x79, 0x5c, 0x7e, 0x7c, 0x7e, 0xa8,
    0x60, 0x7f, 0x75, 0x68, 0x78, 0x5d, 0xa1, 0x63, 0x52, 0x79, 0x5d, 0x7e, 0x7c, 0x7e, 0xa8, 0x60,
    0x7f, 0x75, 0x68, 0x78, 0x5e, 0xa1, 0x63, 0x52, 0x79, 0x5e, 0x7e, 0x7c, 0x7e, 0xa8, 0x60, 0x7f,
    0x75, 0x68] := by
  decide

end Qsv
