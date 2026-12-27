import Polygon.OrbitShearInstantiate

/-! # Total signed vertex displacement of a legal circuit -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark DihedralGroup
variable {n m r : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

def jump (n : ℕ) (s chord : Bool) : ZMod n :=
  if s then (if chord then -2 else -1) else (if chord then 2 else 1)

lemma jump_eq (g : DihedralGroup n) (rev chord : Bool) (j : Fin n) :
    (ZMod.finEquiv n) (perm g (if rev then j else stop chord j) -
      perm g (if rev then stop chord j else j)) =
    jump n (Shear.sign (mirrorFlag g) rev) chord := by
  cases g <;> cases rev <;> cases chord <;>
    simp [stop,perm,jump,mirrorFlag,Shear.sign] <;> ring

variable {O : Order n r (Fin m)} {F : Fin m → Label n A}
theorem legal.total (h : O.legal F) :
    ∑ i, jump n (O.cyclic.sign i) (F i).chord = 0 := by
  let start (i : Fin m) := perm (O.symm i) (if O.rev i then
    stop (F i).chord (F i).j else (F i).j)
  let finish (i : Fin m) := perm (O.symm i) (if O.rev i then
    (F i).j else stop (F i).chord (F i).j)
  have he : ∑ i, finish i = ∑ i, start i := by
    rw [← Equiv.sum_comp O.lab finish,← Equiv.sum_comp O.lab start,
      ← Equiv.sum_comp (Equiv.subRight (1:Fin r)) (fun j => finish (O.lab j))]
    exact Finset.sum_congr rfl fun j _ => h j
  have hj (i : Fin m) : jump n (O.cyclic.sign i) (F i).chord =
      (ZMod.finEquiv n) (finish i - start i) := (jump_eq _ _ _ _).symm
  simp_rw [hj]
  rw [← map_sum,sum_sub_distrib,he,sub_self,map_zero]

end Polygon.Transfer.Shear.Order

