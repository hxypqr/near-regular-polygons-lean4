import Polygon.OrbitShearAlignWalk
import Polygon.OrbitShearAlignDepth

/-! # The relative dihedral copy on a given directed edge -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark DihedralGroup
variable {n m r d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {O : Order n r (Fin m)} {T : Finset (Fin m)} {x y : Fin m}
    {F : Fin m → Label n A}

/-- Dihedral copy of the original side `j` on the unoriented edge
`{u,u+1}`. The flag indicates whether the copy reverses the plane. -/
def edgeCopy (j : Fin n) (u : ZMod n) (b : Bool) : DihedralGroup n :=
  if b then sr (-u - (ZMod.finEquiv n) j - 1) else DihedralGroup.r (u - (ZMod.finEquiv n) j)

lemma edgeCopy_spec (j : Fin n) (u : ZMod n) (b : Bool) :
    (ZMod.finEquiv n) (edge (edgeCopy j u b) j) = u ∧ mirrorFlag (edgeCopy j u b) = b := by
  cases b <;> simp [edgeCopy,edge,mirrorFlag,perm,posIdx]

lemma edgeCopy_unique (j : Fin n) (h : DihedralGroup n) :
    h = edgeCopy j ((ZMod.finEquiv n) (edge h j)) (mirrorFlag h) := by
  cases h <;> simp [edge,mirrorFlag,edgeCopy,perm,posIdx]
  ring

lemma edgeCopy_start (j : Fin n) (h : DihedralGroup n) (b : Bool) :
    (ZMod.finEquiv n) (edge h j) =
    (ZMod.finEquiv n) (perm h (if b then stop false j else j)) -
      (if Shear.sign (mirrorFlag h) b then 1 else 0) := by
  cases h <;> cases b <;> simp [edge,mirrorFlag,Shear.sign,stop,perm] <;> ring

lemma frame_edge (g : DihedralGroup n) {i : Fin m} (h : (F i).chord = false) :
    (ZMod.finEquiv n) (edge (g⁻¹ * O.symm i) (F i).j) =
      O.beginV F g i - (if xor (mirrorFlag g) (O.cyclic.sign i) then 1 else 0) := by
  rw [beginV,h,edgeCopy_start _ _ (O.rev i),frame_sign]
  rfl

omit [NeZero n] in
lemma frame_flag (O : Order n r (Fin m)) (g : DihedralGroup n) (i : Fin m) :
    mirrorFlag (g⁻¹ * O.symm i) = xor (xor (mirrorFlag g) (O.cyclic.sign i)) (O.rev i) := by
  change _ = xor (xor (mirrorFlag g) (Shear.sign (mirrorFlag (O.symm i)) (O.rev i))) _
  rw [← frame_sign]
  cases mirrorFlag (g⁻¹ * O.symm i) <;> cases O.rev i <;> rfl

/-- In the chosen frame the whole string runs along consecutive edges.
The orientation flag `s` is true for traversal in decreasing order. -/
structure Run (O : Order n r (Fin m)) (F : Fin m → Label n A) (g : DihedralGroup n)
    (s : Bool) (T : Finset (Fin m)) (o : Fin m → ℕ) (d : ℕ) (u : ZMod n) (x : Fin m) : Prop where
  size : T.card = d+1
  short : d < r
  segment : ∃ y, O.Segment T d x y
  depth : O.Depth o d x
  side : ∀ i ∈ T, (F i).chord = false
  direction : ∀ i ∈ T, xor (mirrorFlag g) (O.cyclic.sign i) = s
  first : O.beginV F g x = u + if s then 1 else 0

namespace Run
variable {g : DihedralGroup n} {s : Bool} {o : Fin m → ℕ} {u : ZMod n}
    (H : O.Run F g s T o d u x)
include H

lemma mem {k : ℕ} (hk : k ≤ d) : O.slot x k ∈ T := H.segment.choose_spec.slot_mem H.short hk

theorem edge_slot (hl : O.legal F) {k : ℕ} (hk : k ≤ d) :
    let i := O.slot x k
    (ZMod.finEquiv n) (edge (g⁻¹ * O.symm i) (F i).j) =
      u + k * jump n s false := by
  have S := H.segment.choose_spec
  have same (j : Fin m) (hj : j ∈ T) : O.cyclic.sign j = O.cyclic.sign x := by
    have he := (H.direction j hj).trans (H.direction x S.left).symm
    cases e : mirrorFlag g <;> simpa [e] using he
  dsimp only
  rw [frame_edge g (H.side _ (H.mem hk)),S.begin_slot H.short hl H.side same g hk,
    H.direction _ (H.mem hk),H.direction _ S.left,H.first]
  ring

theorem copy_slot (hl : O.legal F) {k : ℕ} (hk : k ≤ d) :
    let i := O.slot x k
    g⁻¹ * O.symm i = edgeCopy (F i).j (u + k * jump n s false) (xor s (O.rev i)) := by
  dsimp only
  have he := edgeCopy_unique (F (O.slot x k)).j (g⁻¹ * O.symm (O.slot x k))
  rwa [H.edge_slot hl hk,frame_flag,H.direction _ (H.mem hk)] at he

end Run
end Polygon.Transfer.Shear.Order

