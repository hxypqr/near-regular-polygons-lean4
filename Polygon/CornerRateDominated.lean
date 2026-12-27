import Polygon.CornerRateBrownian

/-! A dominated extension on a relation, using Hahn–Banach with
a seminorm that only charges the first component. -/

noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory ShapeRate
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

lemma optimize {d a r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (h : ∀ q : ℝ, q*a ≤ d + (|q| * r)^2) : a ≤ (2*√d)*r := by
  rcases hr.eq_or_lt with he|hp
  · subst r
    rw [mul_zero]
    by_contra! ha
    have hh := h ((d+1)/a)
    rw [div_mul_cancel₀ _ ha.ne',mul_zero] at hh
    linarith
  have hs : 0 < √d := by positivity
  have hh := h (√d/r)
  rw [abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne',sq_sqrt hd.le,div_mul_eq_mul_div,
    div_le_iff₀ hp] at hh
  apply le_of_mul_le_mul_left _ hs
  nlinarith [congrArg (fun z => z*r) (Real.sq_sqrt hd.le)]

theorem represent {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [AddCommGroup Y] [Module ℝ Y]
    (S : Submodule ℝ (X × Y)) (f : Y →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ S, f z.2 ≤ c * ‖z.1‖) :
    ∃ v : X, ‖v‖ ≤ c ∧ ∀ z ∈ S, ⟪z.1,v⟫ = f z.2 := by
  let F := f.comp ((LinearMap.snd ℝ X Y).comp S.subtype)
  obtain ⟨g,hg,hb⟩ := exists_extension_of_le_sublinear ⟨S,F⟩ (fun z => c * ‖z.1‖)
    (by
      intro r hr z
      simp only [Prod.smul_fst,norm_smul,Real.norm_of_nonneg hr.le]
      ring)
    (by
      intro x y
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hc)
    (fun z => h z.val z.property)
  have hnorm (z : X × Y) : ‖g z‖ ≤ c * ‖z.1‖ := by
    have ht := hb (-z)
    rw [map_neg,Prod.fst_neg,norm_neg] at ht
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith,hb z⟩
  let L := g.comp (LinearMap.inl ℝ X Y)
  have hl : ∀ x, ‖L x‖ ≤ c*‖x‖ := fun x => hnorm (x,0)
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ X).surjective (L.mkContinuous c hl)
  refine ⟨v,?_,?_⟩
  · rw [← (InnerProductSpace.toDual ℝ X).norm_map v,hv]
    exact L.mkContinuous_norm_le hc hl
  intro z hz
  have h0 : g (0,z.2) = 0 := by
    have h' := hnorm (0,z.2)
    simpa using h'
  rw [real_inner_comm,← InnerProductSpace.toDual_apply_apply,hv]
  change g (z.1,0) = _
  rw [← add_zero (g _),← h0,← map_add,show (z.1,0)+(0,z.2) = z by simp]
  exact hg ⟨z,hz⟩

end Polygon.CornerRate.Cameron
