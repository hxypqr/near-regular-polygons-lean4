import Polygon.OrbitShearAlignPosition

/-! # Vertex walk in an arbitrary dihedral coordinate frame

The labels are allowed independent reversals. A frame acts on every endpoint,
so legal adjacency is retained even in a reflected frame. -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark DihedralGroup
variable {n m r d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {O : Order n r (Fin m)} {T : Finset (Fin m)} {x y : Fin m}
    {F : Fin m → Label n A}

def beginV (O : Order n r (Fin m)) (F : Fin m → Label n A) (g : DihedralGroup n)
    (i : Fin m) : ZMod n :=
  (ZMod.finEquiv n) (perm (g⁻¹ * O.symm i)
    (if O.rev i then stop (F i).chord (F i).j else (F i).j))

def endV (O : Order n r (Fin m)) (F : Fin m → Label n A) (g : DihedralGroup n)
    (i : Fin m) : ZMod n :=
  (ZMod.finEquiv n) (perm (g⁻¹ * O.symm i)
    (if O.rev i then (F i).j else stop (F i).chord (F i).j))

theorem legal.join_vertex (H : O.legal F) (g : DihedralGroup n)
    (h : O.cyclic.pos x + 1 = O.cyclic.pos y) :
    O.endV F g x = O.beginV F g y := by
  obtain ⟨j,rfl⟩ := O.lab.surjective x
  have he := O.cyclic.pos.injective ((O.next j).symm.trans h)
  subst y
  have hj := H (j+1)
  dsimp only at hj
  rw [add_sub_cancel_right] at hj
  rw [endV,beginV,perm_mul,perm_mul,hj]

omit [NeZero n] in
lemma frame_sign (g h : DihedralGroup n) (b : Bool) :
    Shear.sign (mirrorFlag (g⁻¹ * h)) b =
      xor (mirrorFlag g) (Shear.sign (mirrorFlag h) b) := by
  cases g <;> cases h <;> cases b <;> simp [mirrorFlag,Shear.sign]

lemma endV_eq (O : Order n r (Fin m)) (F : Fin m → Label n A) (g : DihedralGroup n)
    (i : Fin m) : O.endV F g i = O.beginV F g i +
      jump n (xor (mirrorFlag g) (O.cyclic.sign i)) (F i).chord := by
  rw [add_comm,← sub_eq_iff_eq_add,endV,beginV,← map_sub,jump_eq,frame_sign]
  rfl

namespace Segment
variable (H : O.Segment T d x y) (hd : d < r) (hl : O.legal F)
    (hs : ∀ j ∈ T, (F j).chord = false)
    (hc : ∀ j ∈ T, O.cyclic.sign j = O.cyclic.sign x)
include H hd hl hs hc

theorem begin_slot (g : DihedralGroup n) {k : ℕ} (hk : k ≤ d) :
    O.beginV F g (O.slot x k) = O.beginV F g x +
      k * jump n (xor (mirrorFlag g) (O.cyclic.sign x)) false := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : k ≤ d := by omega
    have he := H.slot_mem hd hp
    rw [← hl.join_vertex g (O.pos_succ x k),endV_eq,hs _ he,hc _ he,ih hp]
    push_cast
    ring

theorem end_slot (g : DihedralGroup n) {k : ℕ} (hk : k ≤ d) :
    O.endV F g (O.slot x k) = O.beginV F g x +
      (k + 1) * jump n (xor (mirrorFlag g) (O.cyclic.sign x)) false := by
  have he := H.slot_mem hd hk
  rw [endV_eq,hs _ he,hc _ he,H.begin_slot hd hl hs hc g hk]
  ring

theorem final_vertex (g : DihedralGroup n) (hn : n ∣ d) :
    O.endV F g y = O.beginV F g x + jump n (xor (mirrorFlag g) (O.cyclic.sign x)) false := by
  have he := H.end_slot hd hl hs hc g le_rfl
  rwa [H.last_slot,(ZMod.natCast_eq_zero_iff d n).mpr hn,zero_add,one_mul] at he

end Segment
end Polygon.Transfer.Shear.Order

