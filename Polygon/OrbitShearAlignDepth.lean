import Polygon.OrbitShearAlignPosition

/-! # Mirror depth is the distance to the nearer end of the string -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n m r d k : ℕ} [NeZero r] {O : Order n r (Fin m)} {T : Finset (Fin m)}
    {x y a c : Fin m} {o : Fin m → ℕ}

def Depth (O : Order n r (Fin m)) (o : Fin m → ℕ) (d : ℕ) (x : Fin m) : Prop :=
  ∀ j ≤ d, o (O.slot x j) = min j (d-j)

lemma Depth.wrap (H : O.Depth o d x) (S : O.Segment T d x y) (hr : d < r)
    (ha : a ∉ T) (hc : c ∉ T) (hl : O.cyclic.pos a + 1 = O.cyclic.pos x)
    (hh : O.cyclic.pos y + 1 = O.cyclic.pos c) : O.Depth (deeper T o) (d+2) a := by
  intro j hj
  by_cases hz : j = d+2
  · rw [hz,(S.extend hl hh).last_slot]
    simp [deeper,hc]
  cases j with
  | zero => simp [deeper,ha]
  | succ j =>
    have hj' : j ≤ d := by omega
    have hp : O.slot a (j+1) = O.slot x j := by
      apply O.cyclic.pos.injective
      rw [pos_slot,pos_slot,← hl]
      push_cast
      abel
    rw [hp,deeper,if_pos (S.slot_mem hr hj'),H j hj']
    omega

variable [NeZero n] {A : Piece n → Prop} {F : Fin m → Label n A}
    {D : Fin k → Order n r (Fin m)} {E : Finset (Fin m × Fin m)} {w : Fin k → ℝ}

/-- The surviving segment and the exact location of every depth in it.
The choice of which member of a mirror pair comes first is immaterial. -/
theorem StringOf.depth (H : StringOf F D d T o E w) (hr : d+1 < r)
    (i : Fin k) (hi : w i ≠ 0) : ∃ x y, (D i).Segment T d x y ∧ (D i).Depth o d x := by
  induction H with
  | center j hz => exact ⟨j,j,Segment.single _ _,by simp [Depth]⟩
  | pair H a c ha hc hac za zc ih =>
    unfold prune at hi
    split at hi
    next h =>
      obtain ⟨x,y,S,B⟩ := ih (by omega) hi
      obtain ⟨b,hb,hl⟩ := h.1
      obtain ⟨e,he,hj⟩ := h.2
      have h₁ := ((D i).cyclic.same.mp hl).1
      have h₂ := ((D i).cyclic.same.mp hj).1
      rcases S.near ha hb h₁ with ⟨_,ha'⟩|⟨_,ha'⟩ <;>
        rcases S.near hc he h₂ with ⟨_,hc'⟩|⟨_,hc'⟩
      · exact (hac ((D i).cyclic.pos.injective (add_right_cancel (ha'.trans hc'.symm)))).elim
      · exact ⟨a,c,S.extend ha' hc',B.wrap S (by omega) ha hc ha' hc'⟩
      · exact ⟨c,a,by rw [insert_comm]; exact S.extend hc' ha',
          B.wrap S (by omega) hc ha hc' ha'⟩
      · exact (hac ((D i).cyclic.pos.injective (ha'.symm.trans hc'))).elim
    next => contradiction

end Polygon.Transfer.Shear.Order

