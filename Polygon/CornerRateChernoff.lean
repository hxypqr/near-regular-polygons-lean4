import Polygon.CornerRateSchilder

/-! A linear witness gives a Gaussian bound by the moment generating
function. Compact sets admit a finite collection of such witnesses. -/

noncomputable section
namespace Polygon.CornerRate.Tight
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Fernique ShapeRate
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsGaussian μ] {K : Set E}

def witness (μ : Measure E) (d : ℝ) (A : E →L[ℝ] ℝ) :=
  {x | d + Var[A; μ] < A x}

lemma chernoff (hm : (∫ x, id x ∂μ) = 0) (A : E →L[ℝ] ℝ) (d : ℝ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | √(2*t) • x ∈ witness μ d A} ≤ damp d t := by
  have h : HasGaussianLaw A μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map A
  have he : (∫ x, A x ∂μ) = 0 := by
    have hi := A.integral_comp_comm (IsGaussian.hasGaussianLaw_id (μ := μ)).integrable
    rw [hm,map_zero] at hi
    exact hi
  let s := √(2*t)
  have hp : 0 < s := by unfold s; positivity
  let q := s/t
  have hq : 0 < q := by unfold q; positivity
  have hI : Integrable (fun x => exp (q * A x)) μ := by
    rw [← mgf_pos_iff,mgf_gaussianReal h.map_eq_gaussianReal]
    exact exp_pos _
  have hb := measure_ge_le_exp_mul_mgf ((d+Var[A; μ])/s) hq.le hI
  rw [mgf_gaussianReal h.map_eq_gaussianReal,he,zero_mul,zero_add,
    Real.coe_toNNReal _ (variance_nonneg _ _),← Real.exp_add] at hb
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hb.trans_eq ?_)
  · intro x hx
    change d + Var[A; μ] < A (s • x) at hx
    rw [map_smul,smul_eq_mul] at hx
    exact (div_le_iff₀' hp).mpr hx.le
  · unfold damp
    congr 1
    have hh : s^2 = 2*t := Real.sq_sqrt (by positivity)
    unfold q
    field_simp
    ring_nf
    grind

lemma compact_upper (hm : (∫ x, id x ∂μ) = 0) (hc : IsCompact K) {d : ℝ}
    (hw : ∀ x ∈ K, ∃ A, x ∈ witness μ d A) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → μ.real {x | √(2*t) • x ∈ K} ≤ C*damp d t := by
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (witness μ d)
    (fun A => isOpen_lt continuous_const A.continuous)
    (fun x hx => mem_iUnion.mpr (hw x hx))
  refine ⟨s.card,fun t ht => ?_⟩
  let U := fun A => {x | √(2*t) • x ∈ witness μ d A}
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le (μ := μ) s U).trans ?_)
  · intro x hx
    obtain ⟨A,hA,ha⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨A,hA,ha⟩
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := s) (fun A _ => chernoff hm A d ht))

end Polygon.CornerRate.Tight
