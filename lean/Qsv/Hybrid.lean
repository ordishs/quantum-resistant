namespace Qsv

open Classical

abbrev Msg := List UInt8

structure Prims (T : Type) where
  H : Msg → Msg
  sighash : T → Msg
  ecVerify : Msg → Msg → Msg → Prop
  slhVerify : Msg → Msg → Msg → Prop

structure Honest (T : Type) where
  tx : T
  sigE : Msg

variable {T : Type} (P : Prims T) (pkE pkS : Msg)

def Accepts (tx : T) (sigE sigS : Msg) : Prop :=
  P.ecVerify pkE (P.sighash tx) sigE ∧ P.slhVerify pkS (P.H sigE) sigS

def SlhForgery (hs : List (Honest T)) : Prop :=
  ∃ m σ, P.slhVerify pkS m σ ∧ m ∉ hs.map (fun h => P.H h.sigE)

def HashCollision : Prop := ∃ a b, a ≠ b ∧ P.H a = P.H b

def SighashCollision : Prop := ∃ x y : T, x ≠ y ∧ P.sighash x = P.sighash y

def EcSigReuse (hs : List (Honest T)) : Prop :=
  ∃ h ∈ hs, ∃ t : T, P.ecVerify pkE (P.sighash t) h.sigE ∧ P.sighash t ≠ P.sighash h.tx

def EcForgery (hs : List (Honest T)) : Prop :=
  ∃ hh s, P.ecVerify pkE hh s ∧ hh ∉ hs.map (fun h => P.sighash h.tx)

theorem spend_without_owner_breaks_slh_or_hash
    (hs : List (Honest T)) (tx : T) (sigE sigS : Msg)
    (hacc : Accepts P pkE pkS tx sigE sigS)
    (hnew : ∀ h ∈ hs, h.tx ≠ tx) :
    SlhForgery P pkS hs ∨ HashCollision P ∨ SighashCollision P ∨ EcSigReuse P pkE hs := by
  obtain ⟨hec, hslh⟩ := hacc
  by_cases hm : P.H sigE ∈ hs.map (fun h => P.H h.sigE)
  · obtain ⟨h, hh, hHe⟩ := List.mem_map.mp hm
    by_cases hse : sigE = h.sigE
    · by_cases hsh : P.sighash tx = P.sighash h.tx
      · exact Or.inr (Or.inr (Or.inl ⟨tx, h.tx, (hnew h hh).symm, hsh⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, hh, tx, by rw [← hse]; exact hec, hsh⟩))
    · exact Or.inr (Or.inl ⟨sigE, h.sigE, hse, hHe.symm⟩)
  · exact Or.inl ⟨P.H sigE, sigS, hslh, hm⟩

theorem spend_without_owner_breaks_ecdsa_or_sighash
    (hs : List (Honest T)) (tx : T) (sigE sigS : Msg)
    (hacc : Accepts P pkE pkS tx sigE sigS)
    (hnew : ∀ h ∈ hs, h.tx ≠ tx) :
    EcForgery P pkE hs ∨ SighashCollision P := by
  obtain ⟨hec, _⟩ := hacc
  by_cases hm : P.sighash tx ∈ hs.map (fun h => P.sighash h.tx)
  · obtain ⟨h, hh, hsh⟩ := List.mem_map.mp hm
    exact Or.inr ⟨tx, h.tx, (hnew h hh).symm, hsh.symm⟩
  · exact Or.inl ⟨P.sighash tx, sigE, hec, hm⟩

end Qsv
