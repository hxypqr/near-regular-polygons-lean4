import Polygon.OrbitHexWavePrimitive
import Polygon.OrbitShearBlock

/-! # Different hexagon arm lengths have no geometric joint

An unfolded geometric joint puts the product of the two lengths in the
ground field. For the hexagon this field lies in the span of 1 and √3,
which misses every product of two distinct prescribed arms. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Physical Transfer OrbitMark Concrete

private lemma ground_hex {x : ℝ} (h : x ∈ Unfolding.ground 6) :
    ∃ a b : Radical.base, x = (a:ℝ) + (b:ℝ)*√3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold Unfolding.ground at h
  induction h using Subfield.closure_induction with
  | mem x hx =>
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨0,1,by norm_num [Real.cos_pi_div_six]; ring⟩
  | one => exact ⟨1,0,by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a,b,rfl⟩ := h₁
    obtain ⟨c,d,rfl⟩ := h₂
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | neg x _ h₁ =>
    obtain ⟨a,b,rfl⟩ := h₁
    exact ⟨-a,-b,by push_cast; ring⟩
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a,b,rfl⟩ := h₁
    obtain ⟨c,d,rfl⟩ := h₂
    refine ⟨a*c+(1+1+1)*b*d,b*c+a*d,?_⟩
    push_cast
    linear_combination (b:ℝ) * (d:ℝ) * hs
  | inv x _ h₁ =>
    by_cases hx : x = 0
    · exact ⟨0,0,by simp [hx]⟩
    obtain ⟨a,b,rfl⟩ := h₁
    have hn : (a:ℝ) - b * √3 ≠ 0 := by
      intro he
      have ha := sub_eq_zero.mp he
      by_cases hb : (b:ℝ) = 0
      · exact hx (by rw [ha,hb]; ring)
      have hh := Radical.base.div_mem a.property b.property
      rw [ha,mul_div_cancel_left₀ _ hb] at hh
      have hm := Radical.nonsquare prime primes Concrete.distinct
        (Finset.singleton_nonempty (some none))
      have hir := irrational_sqrt_natCast_iff.mpr hm
      simp only [Finset.prod_singleton,prime,Nat.cast_ofNat] at hir
      exact hir hh
    refine ⟨a/(a^2-(1+1+1)*b^2),-b/(a^2-(1+1+1)*b^2),?_⟩
    have he : (a:ℝ)^2 - 3*(b:ℝ)^2 = (a+b*√3)*(a-b*√3) := by
      linear_combination (b:ℝ)^2 * hs
    push_cast
    rw [show (1:ℝ)+1+1 = 3 by norm_num]
    rw [div_mul_eq_mul_div,←add_div,he,neg_mul,←sub_eq_add_neg]
    field_simp

theorem segment_product_ne (j : Fin 12) {i k : Fin 3} (hik : i ≠ k) :
    segment j i * segment j k ∉ Unfolding.ground 6 := by
  have hd : ∀ i k, i ≠ k → Disjoint (letters j i) (letters j k) ∧
      letters j i ∪ letters j k ≠ ∅ ∧ letters j i ∪ letters j k ≠ {some none} := by
    fin_cases j <;> decide
  obtain ⟨hd,h₁,h₂⟩ := hd i k hik
  have he : segment j i * segment j k = Radical.word prime (letters j i ∪ letters j k) := by
    rw [segment_word,segment_word,Radical.word,Radical.word,Radical.word,Finset.prod_union hd]
  rw [he]
  intro h
  obtain ⟨a,b,ha⟩ := ground_hex h
  apply (Radical.independent prime primes Concrete.distinct).notMem_span
  rw [ha]
  have hb : (a:ℝ) + b*√3 =
      a • Radical.word prime ∅ + b • Radical.word prime {some none} := by
    simp [Radical.word,prime,Subfield.smul_def]
  rw [hb]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_,h₁.symm,rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,h₂.symm,rfl⟩))

end Polygon.Hexagon.Packet

