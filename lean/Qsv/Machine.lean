namespace Qsv

abbrev Bytes := List UInt8

abbrev Stack := List Bytes

def leToNat : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leToNat bs

def natToLeF : Nat → Nat → Bytes
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 256).toUInt8 :: natToLeF f (n / 256)

def natToLe (n : Nat) : Bytes := natToLeF (n + 1) n

def topByte (b : Bytes) : Nat := (b.getLast?.map (·.toNat)).getD 0

def numEnc (n : Nat) : Bytes :=
  let b := natToLe n
  if 128 ≤ topByte b then b ++ [0] else b

def numDec (b : Bytes) : Option Nat :=
  if topByte b < 128 then some (leToNat b) else none

def castBool (b : Bytes) : Bool := !(b.all (· == 0))

inductive Op where
  | push (b : Bytes)
  | dup
  | over
  | nip
  | rot
  | swap
  | drop
  | pick
  | roll
  | lte
  | cat
  | split
  | sha256
  | add
  | sub
  | div
  | mod
  | num2bin
  | bin2num
  | equal

inductive Instr where
  | op (o : Op)
  | ite (body : List Op)

def rollAt : Nat → Stack → Option Stack
  | k, st => if h : k < st.length then some (st[k] :: st.eraseIdx k) else none

def stepOp (sha : Bytes → Bytes) : Op → Stack → Option Stack
  | .push b, st => some (b :: st)
  | .dup, a :: r => some (a :: a :: r)
  | .over, a :: b :: r => some (b :: a :: b :: r)
  | .nip, a :: _ :: r => some (a :: r)
  | .rot, a :: b :: c :: r => some (c :: a :: b :: r)
  | .swap, a :: b :: r => some (b :: a :: r)
  | .drop, _ :: r => some r
  | .pick, n :: r => do
      let k ← numDec n
      let v ← r[k]?
      some (v :: r)
  | .roll, n :: r => do
      let k ← numDec n
      rollAt k r
  | .lte, bb :: aa :: r => do
      let x ← numDec aa
      let y ← numDec bb
      some ((if x ≤ y then [1] else []) :: r)
  | .cat, b :: a :: r => some ((a ++ b) :: r)
  | .split, n :: a :: r => do
      let k ← numDec n
      if k ≤ a.length then some (a.drop k :: a.take k :: r) else none
  | .sha256, a :: r => some (sha a :: r)
  | .add, bb :: aa :: r => do
      let x ← numDec aa
      let y ← numDec bb
      some (numEnc (x + y) :: r)
  | .sub, bb :: aa :: r => do
      let x ← numDec aa
      let y ← numDec bb
      if y ≤ x then some (numEnc (x - y) :: r) else none
  | .div, bb :: aa :: r => do
      let x ← numDec aa
      let y ← numDec bb
      if y = 0 then none else some (numEnc (x / y) :: r)
  | .mod, bb :: aa :: r => do
      let x ← numDec aa
      let y ← numDec bb
      if y = 0 then none else some (numEnc (x % y) :: r)
  | .num2bin, n :: a :: r => do
      let k ← numDec n
      let x ← numDec a
      let m := numEnc x
      if m.length ≤ k then some ((m ++ List.replicate (k - m.length) 0) :: r) else none
  | .bin2num, a :: r => do
      let x ← numDec a
      some (numEnc x :: r)
  | .equal, b :: a :: r => some ((if a = b then [1] else []) :: r)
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

theorem runOps_append (sha : Bytes → Bytes) (a b : List Op) (st : Stack) :
    runOps sha (a ++ b) st = (runOps sha a st).bind (runOps sha b) := by
  induction a generalizing st with
  | nil => simp [runOps]
  | cons o os ih =>
    simp only [List.cons_append, runOps]
    cases stepOp sha o st <;> simp [ih]

theorem leToNat_natToLeF (f n : Nat) (h : n < 256 ^ f) : leToNat (natToLeF f n) = n := by
  induction f generalizing n with
  | zero => simp at h; simp [natToLeF, leToNat, h]
  | succ f ih =>
    by_cases hn : n = 0
    · simp [natToLeF, hn, leToNat]
    · have h2 : n / 256 < 256 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [Nat.pow_succ] at h
        omega
      have e := ih (n / 256) h2
      simp only [natToLeF, hn, ite_false, leToNat, e]
      have : (n % 256).toUInt8.toNat = n % 256 := by simp [Nat.toUInt8]
      omega

theorem fuel_ok (n : Nat) : n < 256 ^ (n + 1) := by
  have := Nat.lt_pow_self (show 1 < 256 by omega) (n := n + 1)
  omega

theorem leToNat_natToLe (n : Nat) : leToNat (natToLe n) = n :=
  leToNat_natToLeF _ _ (fuel_ok n)

theorem leToNat_append_zero (b : Bytes) : leToNat (b ++ [0]) = leToNat b := by
  induction b with
  | nil => simp [leToNat]
  | cons x xs ih => simp [leToNat, ih]

theorem numDec_numEnc (n : Nat) : numDec (numEnc n) = some n := by
  by_cases h : 128 ≤ topByte (natToLe n)
  · have e : numEnc n = natToLe n ++ [0] := by simp [numEnc, h]
    have ht : topByte (natToLe n ++ [0]) = 0 := by simp [topByte]
    rw [e]
    simp [numDec, ht, leToNat_append_zero, leToNat_natToLe]
  · have h' : topByte (natToLe n) < 128 := by omega
    have e : numEnc n = natToLe n := by simp [numEnc, h]
    rw [e]
    simp [numDec, h', leToNat_natToLe]

def encPush : Bytes → Bytes
  | [] => [0x00]
  | [b] => if 1 ≤ b.toNat ∧ b.toNat ≤ 16 then [0x50 + b] else [0x01, b]
  | b => b.length.toUInt8 :: b

def encOp : Op → Bytes
  | .push b => encPush b
  | .dup => [0x76]
  | .over => [0x78]
  | .nip => [0x77]
  | .rot => [0x7b]
  | .swap => [0x7c]
  | .drop => [0x75]
  | .pick => [0x79]
  | .roll => [0x7a]
  | .lte => [0xa1]
  | .cat => [0x7e]
  | .split => [0x7f]
  | .sha256 => [0xa8]
  | .add => [0x93]
  | .sub => [0x94]
  | .div => [0x96]
  | .mod => [0x97]
  | .num2bin => [0x80]
  | .bin2num => [0x81]
  | .equal => [0x87]

def encInstr : Instr → Bytes
  | .op o => encOp o
  | .ite body => [0x63] ++ body.flatMap encOp ++ [0x68]

def encode (is : List Instr) : Bytes := is.flatMap encInstr

end Qsv
