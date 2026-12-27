import Polygon.OrbitBandClosure

/-! # Positions and vertices of a directed run in a surviving cyclic order -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n m r d : ℕ} [NeZero r] {O : Order n r (Fin m)}
    {T : Finset (Fin m)} {x y : Fin m}

/-- Label reached after exactly `k` positive steps in the cyclic order. -/
def slot (O : Order n r (Fin m)) (x : Fin m) (k : ℕ) : Fin m :=
  O.cyclic.pos.symm (O.cyclic.pos x + k)

lemma pos_slot (O : Order n r (Fin m)) (x : Fin m) (k : ℕ) :
    O.cyclic.pos (O.slot x k) = O.cyclic.pos x + k := by simp [slot]

@[simp] lemma slot_zero (O : Order n r (Fin m)) (x : Fin m) :
    O.slot x 0 = x := by simp [slot]

lemma pos_succ (O : Order n r (Fin m)) (x : Fin m) (k : ℕ) :
    O.cyclic.pos (O.slot x k) + 1 = O.cyclic.pos (O.slot x (k+1)) := by
  simp [pos_slot, add_assoc]

lemma slot_injective (O : Order n r (Fin m)) (x : Fin m) {i j : ℕ} (hi : i < r)
    (hj : j < r) (h : O.slot x i = O.slot x j) : i = j := by
  have e := congrArg O.cyclic.pos h
  rw [pos_slot,pos_slot] at e
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
    using congrArg ZMod.val (add_left_cancel e)

namespace Segment
variable (H : O.Segment T d x y)
include H

theorem last_slot : O.slot x d = y :=
  O.cyclic.pos.injective ((O.pos_slot x d).trans H.width)

theorem slot_mem (hd : d < r) {i : ℕ} (hi : i ≤ d) : O.slot x i ∈ T := by
  induction i with
  | zero => simpa using H.left
  | succ i ih =>
    by_contra hn
    have he := H.after _ (ih (by omega)) _ hn (O.pos_succ x i)
    have := O.slot_injective x (by omega : i < r) hd (he.trans H.last_slot.symm)
    omega

theorem slots (hd : d < r) (hc : T.card = d+1) :
    (range (d+1)).image (O.slot x) = T := by
  have hinj : Set.InjOn (O.slot x) (↑(range (d+1)) : Set ℕ) := by
    intro i hi j hj h
    simp only [mem_coe,mem_range] at hi hj
    exact O.slot_injective x (by omega) (by omega) h
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact H.slot_mem hd (Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [card_image_of_injOn hinj,card_range,hc]

theorem sum_slots {B : Type*} [AddCommMonoid B] (hd : d < r) (hc : T.card = d+1)
    (f : Fin m → B) : ∑ i ∈ T, f i = ∑ i ∈ range (d+1), f (O.slot x i) := by
  rw [← H.slots hd hc,Finset.sum_image]
  intro i hi j hj h
  simp only [mem_coe,mem_range] at hi hj
  exact O.slot_injective x (by omega) (by omega) h

theorem unique_slot (hd : d < r) (hc : T.card = d+1) {j : Fin m} (hj : j ∈ T) :
    ∃! i : ℕ, i ≤ d ∧ O.slot x i = j := by
  rw [← H.slots hd hc] at hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  refine ⟨i,⟨h,rfl⟩,?_⟩
  rintro k ⟨hk,he⟩
  exact O.slot_injective x (by omega) (by omega) he

end Segment
end Polygon.Transfer.Shear.Order

