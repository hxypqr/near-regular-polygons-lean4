import Polygon.OrbitBandBlock
import Polygon.OrbitBandMirror

/-! # Exact product over the edges between three blocks -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {a b c : Fin m} {p : Fin m → ℝ} {T : Finset (Fin m)}
    {O : Order n r (Fin m)} {z : Fin m → Bool}

def Port (O : Order n r (Fin m)) (a : Fin m) (T : Finset (Fin m)) (b : Fin m) :=
  b ∈ T ∧ ∀ j ∈ T, O.cyclic.Near a j → j = b

omit [NeZero n] in
theorem Port.product (h : O.Port a T b) (ha : a ∉ T)
    (G : Fin m × Fin m → ℝ)
    (hg : ∀ e, O.cyclic.pos e.1 + 1 ≠ O.cyclic.pos e.2 → G e = 1) :
    ∏ e ∈ links a T, G e = G (a,b) * G (b,a) := by
  have hn : a ≠ b := by rintro rfl; exact ha h.1
  have hs : ({(a,b),(b,a)} : Finset _) ⊆ links a T := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [h.1]
  have he := Finset.prod_subset hs (f := G) (by
    intro e he hh
    apply hg
    intro hp
    rcases mem_links.mp he with ⟨he,ht⟩ | ⟨ht,he⟩
    · have hb := h.2 _ ht (.inl (by rwa [← he]))
      exact hh (by rw [← he,← hb];simp)
    · have hb := h.2 _ ht (.inr (by rwa [← he]))
      exact hh (by rw [← he,← hb];simp))
  rw [← he]
  simp [hn]

lemma split_bridge (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c) (G : Fin m × Fin m → ℝ) :
    ∏ e ∈ bridge a c T, G e =
      (∏ e ∈ links a T, G e) * (∏ e ∈ links c T, G e) * (G (a,c) * G (c,a)) := by
  have h₁ : Disjoint (links a T) (links c T) := by
    rw [Finset.disjoint_left]
    intro e he hf
    rcases mem_links.mp he with ⟨h,h'⟩ | ⟨h',h⟩ <;>
      rcases mem_links.mp hf with ⟨g,g'⟩ | ⟨g',g⟩
    · exact hac (h.symm.trans g)
    · exact hc (g ▸ h')
    · exact hc (g ▸ h')
    · exact hac (h.symm.trans g)
  have h₂ : Disjoint (links a T ∪ links c T) {(a,c),(c,a)} := by
    rw [Finset.disjoint_right]
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [ha,hc]
  rw [bridge,Finset.prod_union h₂,Finset.prod_union h₁]
  simp [hac]

omit [NeZero n] in
theorem Port.contact_weight (h : O.Port a T b) (ha : a ∉ T)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) {u v : ℝ}
    (hz : z a = false) (hz' : z b = false)
    (hu : units n (p a) = u) (hv : units n (p b) = v) :
    ∏ e ∈ links a T, O.factor z p e = Contact.factor n u v (O.cyclic.contact a b) := by
  rw [h.product ha _ (fun e he => by simp [factor,he])]
  obtain ⟨he,hf⟩ := O.side_pair hz hz' hu hv
  rw [he,hf]
  exact O.cyclic.pair hr h₅ _ _ _ _

end Polygon.Transfer.Shear.Order
