import Polygon.OrbitBandPorts

/-! # Boundary labels of a consecutive block in the original cyclic order -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r d : ℕ} [NeZero r] {O : Order n r (Fin m)} {T : Finset (Fin m)}
    {x y a b c : Fin m}

structure Segment (O : Order n r (Fin m)) (T : Finset (Fin m)) (d : ℕ) (x y : Fin m) : Prop where
  left : x ∈ T
  right : y ∈ T
  width : O.cyclic.pos x + d = O.cyclic.pos y
  before : ∀ i ∈ T, ∀ j ∉ T, O.cyclic.pos j + 1 = O.cyclic.pos i → i = x
  after : ∀ i ∈ T, ∀ j ∉ T, O.cyclic.pos i + 1 = O.cyclic.pos j → i = y

theorem Segment.single (O : Order n r (Fin m)) (x : Fin m) :
    O.Segment {x} 0 x x := by
  constructor <;> simp

namespace Segment
variable (h : O.Segment T d x y)

include h in
theorem near (ha : a ∉ T) (hb : b ∈ T) (hn : O.cyclic.Near a b) :
    (b = x ∧ O.cyclic.pos a + 1 = O.cyclic.pos x) ∨
    (b = y ∧ O.cyclic.pos y + 1 = O.cyclic.pos a) := by
  rcases hn with hn|hn
  · have he := h.before b hb a ha hn
    exact .inl ⟨he,he ▸ hn⟩
  · have he := h.after b hb a ha hn
    exact .inr ⟨he,he ▸ hn⟩

omit [NeZero r] in
lemma nonzero {q : ℕ} (hq : 0 < q) (hr : q < r) : (q : ZMod r) ≠ 0 := by
  intro he
  exact (not_le.mpr hr) (Nat.le_of_dvd hq ((ZMod.natCast_eq_zero_iff q r).mp he))

include h in
theorem unique_side (hr : d+2 < r) (a : Fin m)
    (he : O.cyclic.pos a + 1 = O.cyclic.pos x) :
    O.cyclic.pos y + 1 ≠ O.cyclic.pos a := by
  intro hf
  apply nonzero (q := d+2) (by omega) hr
  push_cast
  linear_combination he + h.width + hf

include h in
theorem port (hr : d+2 < r) (ha : a ∉ T) :
    ∃ b, O.Port a T b ∧ (b = x ∨ b = y) := by
  by_cases he : O.cyclic.pos a + 1 = O.cyclic.pos x
  · refine ⟨x,⟨h.left,?_⟩,.inl rfl⟩
    intro b hb hn
    rcases h.near ha hb hn with ⟨he',_⟩ | ⟨_,hf⟩
    · exact he'
    · exact (h.unique_side hr _ he hf).elim
  · refine ⟨y,⟨h.right,?_⟩,.inr rfl⟩
    intro b hb hn
    rcases h.near ha hb hn with ⟨_,he'⟩ | ⟨hf,_⟩
    · exact (he he').elim
    · exact hf

include h in
theorem separated (hr : d+3 < r) (hl : O.cyclic.pos a + 1 = O.cyclic.pos x)
    (hh : O.cyclic.pos y + 1 = O.cyclic.pos c) : ¬O.cyclic.Near a c := by
  rintro (he|he)
  · apply nonzero (q := d+1) (by omega) (by omega : d+1 < r)
    push_cast
    linear_combination hl + h.width + hh - he
  · apply nonzero (q := d+3) (by omega) hr
    push_cast
    linear_combination hl + h.width + hh + he

include h in
theorem extend (hl : O.cyclic.pos a + 1 = O.cyclic.pos x)
    (hh : O.cyclic.pos y + 1 = O.cyclic.pos c) :
    O.Segment (insert a (insert c T)) (d+2) a c := by
  refine ⟨by simp,by simp,?_,?_,?_⟩
  · push_cast
    linear_combination hl + h.width + hh
  · intro i hi j hj hp
    simp only [Finset.mem_insert] at hi hj
    rcases hi with rfl|rfl|hi
    · rfl
    · have he := O.cyclic.pos.injective (add_right_cancel (hp.trans hh.symm))
      exact (hj (.inr (.inr (he.symm ▸ h.right)))).elim
    · have hix := h.before i hi j (fun h => hj (.inr (.inr h))) hp
      rw [hix] at hp
      exact (hj (.inl (O.cyclic.pos.injective (add_right_cancel (hp.trans hl.symm))))).elim
  · intro i hi j hj hp
    simp only [Finset.mem_insert] at hi hj
    rcases hi with rfl|rfl|hi
    · have he := O.cyclic.pos.injective (hp.symm.trans hl)
      exact (hj (.inr (.inr (he.symm ▸ h.left)))).elim
    · rfl
    · have hiy := h.after i hi j (fun h => hj (.inr (.inr h))) hp
      rw [hiy] at hp
      exact (hj (.inr (.inl (O.cyclic.pos.injective (hp.symm.trans hh))))).elim

end Segment
end Polygon.Transfer.Shear.Order
