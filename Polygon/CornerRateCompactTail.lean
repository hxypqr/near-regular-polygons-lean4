import Polygon.CornerRateSchilder

/-! Fernique's rotation argument with a compact absolutely convex set
instead of a norm ball. The rotated coordinates must both escape the
preceding dilation. -/

noncomputable section
namespace Polygon.CornerRate.Tight
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Fernique ShapeRate
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsGaussian μ] {K : Set E}

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
lemma escape (hk : AbsConvex ℝ K) {r : ℝ} (hr : 0 ≤ r)
    {x y : E} (hx : x ∈ K) (hy : y ∉ (√2*r+1) • K) :
    (ContinuousLinearMap.rotation (-(π / 4)) (x,y)).1 ∉ r • K ∧
    (ContinuousLinearMap.rotation (-(π / 4)) (x,y)).2 ∉ r • K := by
  have hh : √2 * (√2 / 2) = 1 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have neg {u : E} (hu : u ∈ K) : -u ∈ K := by
    simpa using hk.1.smul_mem (show ‖(-1:ℝ)‖ ≤ 1 by simp) hu
  rw [hk.2.add_smul (by positivity) zero_le_one,one_smul] at hy
  simp only [ContinuousLinearMap.rotation_apply,cos_neg,cos_pi_div_four,sin_neg,
    sin_pi_div_four,neg_neg,neg_smul]
  constructor
  · rintro ⟨z,hz,he⟩
    dsimp only at he
    apply hy
    refine ⟨_,Set.smul_mem_smul_set (a := √2*r) (neg hz),x,hx,?_⟩
    rw [smul_neg,mul_smul,he,smul_add,smul_neg,smul_smul,smul_smul,hh,one_smul,one_smul]
    abel_nf
  · rintro ⟨z,hz,he⟩
    dsimp only at he
    apply hy
    refine ⟨_,Set.smul_mem_smul_set (a := √2*r) hz,-x,neg hx,?_⟩
    rw [mul_smul,he,smul_add,smul_smul,smul_smul,hh,one_smul,one_smul]
    abel_nf

lemma step (hm : (∫ x, id x ∂μ) = 0) (hc : IsCompact K) (hk : AbsConvex ℝ K)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real K * μ.real ((√2*r+1) • K)ᶜ ≤ (μ.real (r • K)ᶜ)^2 := by
  let T := (r • K)ᶜ ×ˢ (r • K)ᶜ
  have ht : MeasurableSet T := (hc.smul r).measurableSet.compl.prod (hc.smul r).measurableSet.compl
  have he : (μ.prod μ).real T = (μ.prod μ).real
      (ContinuousLinearMap.rotation (-(π / 4)) ⁻¹' T) := by
    rw [Measure.real,Measure.real,← Measure.map_apply
      (ContinuousLinearMap.rotation (-(π / 4))).measurable ht,IsGaussian.map_rotation_eq_self hm]
  rw [← measureReal_prod_prod,pow_two,← measureReal_prod_prod,he]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact escape hk hr hx hy

end Polygon.CornerRate.Tight
