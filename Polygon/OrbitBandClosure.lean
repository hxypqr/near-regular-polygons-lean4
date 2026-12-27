import Polygon.OrbitBandWalk
import Polygon.OrbitBandString

/-! # Vertex closure forces a common orientation on the two strings -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n m r k l : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {O : Order n r (Fin m)} {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w : Fin k → ℝ} {T U : Finset (Fin m)} {E : Finset (Fin m × Fin m)}
    {offset : Fin m → ℕ}

theorem StringOf.size (H : StringOf F D l T offset E w) :
    T.card = l+1 := by
  induction H with
  | center => simp
  | pair H a c ha hc hac za zc ih =>
    rw [card_insert_of_notMem (by simp [ha,hac]),card_insert_of_notMem hc,ih]

theorem StringOf.net (H : StringOf F D l T offset E w)
    (hl : l+1 < r) (hd : n ∣ l) (i : Fin k) (hi : w i ≠ 0)
    {x : Fin m} (hx : x ∈ T) :
    ∑ j ∈ T, jump n ((D i).cyclic.sign j) (F j).chord =
      jump n ((D i).cyclic.sign x) false := by
  have he : (l : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff l n).mpr hd
  have hh := H.aligned hl i hi
  have hc (j : Fin m) (hj : j ∈ T) :
      jump n ((D i).cyclic.sign j) (F j).chord =
      jump n ((D i).cyclic.sign x) false := by rw [H.side _ hj,hh.sign j hj x hx]
  rw [Finset.sum_congr rfl hc,Finset.sum_const,H.size,nsmul_eq_mul]
  simp [he]

omit [NeZero n] in
theorem jump_orientation (h₅ : 5 ≤ n) (s t f : Bool)
    (h : jump n s false + jump n t false + jump n f true = 0) :
    s = t ∧ f = !s := by
  have h₂ : (2 : ZMod n) ≠ 0 := by
    intro he
    have h' : ((2:ℕ) : ZMod n) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 n).mp h')
    omega
  have h₄ : (4 : ZMod n) ≠ 0 := by
    intro he
    have h' : ((4:ℕ) : ZMod n) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 4) ((ZMod.natCast_eq_zero_iff 4 n).mp h')
    omega
  cases s <;> cases t <;> cases f <;> norm_num [jump] at h ⊢ <;>
    first | exact (h₂ (by linear_combination h)).elim
          | exact (h₂ (by linear_combination -h)).elim
          | exact (h₄ (by linear_combination h)).elim

theorem legal.orientation (H : O.legal F) (h₅ : 5 ≤ n)
    {x y z : Fin m} (hu : Disjoint U T) (hz : z ∉ U ∪ T)
    (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (h₁ : ∑ j ∈ U, jump n (O.cyclic.sign j) (F j).chord = jump n (O.cyclic.sign x) false)
    (h₂ : ∑ j ∈ T, jump n (O.cyclic.sign j) (F j).chord = jump n (O.cyclic.sign y) false) :
    O.cyclic.sign x = O.cyclic.sign y ∧ O.cyclic.sign z = !O.cyclic.sign x := by
  have he := H.total
  rw [← hall,Finset.sum_insert hz,Finset.sum_union hu,hc,h₁,h₂,add_comm] at he
  exact jump_orientation h₅ _ _ _ he

end Polygon.Transfer.Shear.Order
