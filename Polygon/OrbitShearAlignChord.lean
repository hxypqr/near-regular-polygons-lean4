import Polygon.OrbitShearAlignWalk

/-! # The reference frame selected by a labelled span-two chord -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark DihedralGroup
variable {n m r : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

/-- The chosen reference copy sends the labelled chord from `2` to `0`. -/
def closingCopy (j : Fin n) : DihedralGroup n :=
  sr (-(ZMod.finEquiv n) j - 2)

def chordFrame (O : Order n r (Fin m)) (F : Fin m → Label n A) (z : Fin m) : DihedralGroup n :=
  O.symm z * closingCopy (F z).j

omit [NeZero r] in
lemma chordFrame_rel (O : Order n r (Fin m)) (F : Fin m → Label n A) (z : Fin m) :
    (O.chordFrame F z)⁻¹ * O.symm z = closingCopy (F z).j := by
  simp [chordFrame,closingCopy]

lemma closingCopy_ends (j : Fin n) :
    (ZMod.finEquiv n) (perm (closingCopy j) j) = 2 ∧
    (ZMod.finEquiv n) (perm (closingCopy j) (stop true j)) = 0 := by
  simp [closingCopy,perm,posIdx,stop]
  ring

omit [NeZero r] in
lemma chord_finish (O : Order n r (Fin m)) (F : Fin m → Label n A) {z : Fin m}
    (hz : (F z).chord = true) :
    O.endV F (O.chordFrame F z) z = if O.rev z then 2 else 0 := by
  rw [endV,hz,chordFrame_rel]
  split
  · exact (closingCopy_ends _).1
  · exact (closingCopy_ends _).2

lemma chord_sign (O : Order n r (Fin m)) (F : Fin m → Label n A) {z i : Fin m}
    (hs : O.cyclic.sign z = !O.cyclic.sign i) :
    xor (mirrorFlag (O.chordFrame F z)) (O.cyclic.sign i) = O.rev z := by
  have e := frame_sign (O.chordFrame F z) (O.symm z) (O.rev z)
  change _ = xor _ (O.cyclic.sign z) at e
  rw [chordFrame_rel,hs] at e
  change xor true _ = _ at e
  cases h₁ : mirrorFlag (O.chordFrame F z) <;> cases h₂ : O.cyclic.sign i <;>
    cases h₃ : O.rev z <;> simp [h₁,h₂,h₃] at e ⊢

end Polygon.Transfer.Shear.Order

