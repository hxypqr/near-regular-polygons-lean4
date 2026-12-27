import Polygon.OrbitBandSegment
import Polygon.OrbitBandIteration

/-! # Extracting both contact labels from cyclic order -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d : ℕ} [NeZero r] {O : Order n r (Fin m)} {T : Finset (Fin m)}
    {x y a b c e : Fin m}

theorem Segment.wrap (h : O.Segment T d x y) (hr : d+3 < r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (hb : b ∈ T) (he : e ∈ T)
    (hl : O.cyclic.contact a b = .same) (hj : O.cyclic.contact e c = .same) :
    O.cyclic.contact a c = .absent ∧
    (O.Segment (insert a (insert c T)) (d+2) a c ∨
      O.Segment (insert a (insert c T)) (d+2) c a) := by
  have h₁ := (O.cyclic.same.mp hl).1
  have h₂ : O.cyclic.Near c e := Or.symm (O.cyclic.same.mp hj).1
  rcases h.near ha hb h₁ with ⟨_,h₁⟩|⟨_,h₁⟩ <;>
    rcases h.near hc he h₂ with ⟨_,h₂⟩|⟨_,h₂⟩
  · exact (hac (O.cyclic.pos.injective (add_right_cancel (h₁.trans h₂.symm)))).elim
  · exact ⟨if_neg (h.separated hr h₁ h₂),.inl (h.extend h₁ h₂)⟩
  · have hn : ¬O.cyclic.Near a c := fun hn => h.separated hr h₂ h₁ (Or.symm hn)
    exact ⟨if_neg hn,.inr (by rw [Finset.insert_comm]; exact h.extend h₂ h₁)⟩
  · exact (hac (O.cyclic.pos.injective (h₁.symm.trans h₂))).elim

structure Ends (O : Order n r (Fin m)) (T : Finset (Fin m)) (offset : Fin m → ℕ)
    (d : ℕ) : Prop where
  segment : ∃ x y, O.Segment T d x y ∧ offset x = 0 ∧ offset y = 0
  sign : ∀ i ∈ T, ∀ j ∈ T, O.cyclic.sign i = O.cyclic.sign j

variable {offset : Fin m → ℕ}

theorem Ends.port (h : O.Ends T offset d) (hr : d+3 < r) (ha : a ∉ T) :
    ∃ b, O.Port a T b ∧ offset b = 0 := by
  obtain ⟨x,y,hs,hx,hy⟩ := h.segment
  obtain ⟨b,hb,he⟩ := hs.port (by omega) ha
  exact ⟨b,hb,he.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩

theorem Ends.wrap (h : O.Ends T offset d) (hr : d+3 < r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (hb : b ∈ T) (he : e ∈ T)
    (hl : O.cyclic.contact a b = .same) (hj : O.cyclic.contact e c = .same) :
    O.cyclic.contact a c = .absent ∧
      O.Ends (insert a (insert c T)) (deeper T offset) (d+2) := by
  obtain ⟨x,y,hs,_,_⟩ := h.segment
  obtain ⟨hh,hs'⟩ := hs.wrap hr ha hc hac hb he hl hj
  refine ⟨hh,⟨?_,?_⟩⟩
  · rcases hs' with h'|h'
    · exact ⟨a,c,h',by simp [deeper,ha],by simp [deeper,hc]⟩
    · exact ⟨c,a,h',by simp [deeper,hc],by simp [deeper,ha]⟩
  · have hs (i) (hi : i ∈ insert a (insert c T)) : O.cyclic.sign i = O.cyclic.sign b := by
      simp only [Finset.mem_insert] at hi
      rcases hi with rfl|rfl|hi
      · exact (O.cyclic.same.mp hl).2
      · exact (O.cyclic.same.mp hj).2.symm.trans (h.sign e he b hb)
      · exact h.sign i hi b hb
    exact fun i hi j hj => (hs i hi).trans (hs j hj).symm

end Polygon.Transfer.Shear.Order

