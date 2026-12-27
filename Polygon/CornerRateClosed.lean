import Polygon.CornerRateChernoff
import Polygon.CornerRateTight

/-! Gaussian upper bound on a closed set from pointwise linear witnesses. -/

noncomputable section
namespace Polygon.CornerRate.Tight
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Fernique ShapeRate
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsGaussian μ] {K : Set E}

theorem closed_upper (hm : (∫ x, id x ∂μ) = 0) (hc : IsClosed K)
    {b d : ℝ} (hb : 0 < b) (hbd : b < d) (hw : ∀ x ∈ K, ∃ A, x ∈ witness μ d A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), μ.real {x | √(2*t) • x ∈ K} ≤ damp b t := by
  obtain ⟨T,ht,htail⟩ := tight hm (hb.trans hbd)
  obtain ⟨C,hC⟩ := compact_upper hm (ht.inter_right hc) (fun x hx => hw x hx.2)
  have hlim := (damp_zero (sub_pos.mpr hbd)).const_mul (1+C)
  rw [mul_zero] at hlim
  filter_upwards [self_mem_nhdsWithin,htail,hlim.eventually (gt_mem_nhds one_pos)]
    with t (ht : 0 < t) htail hsmall
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans ((add_le_add htail (hC t ht)).trans ?_))
  · intro x hx
    by_cases h : √(2*t) • x ∈ T
    · exact Or.inr ⟨h,hx⟩
    · exact Or.inl h
  rw [← div_damp] at hsmall
  rw [← mul_div_assoc,div_lt_iff₀ (damp_pos _ _),one_mul,add_mul,one_mul] at hsmall
  exact hsmall.le

end Polygon.CornerRate.Tight
