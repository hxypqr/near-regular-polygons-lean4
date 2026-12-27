import Polygon.CornerRateCompactTail

/-! Exponential tightness in the norm topology. -/

noncomputable section
namespace Polygon.CornerRate.Tight
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Fernique ShapeRate
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsGaussian μ] {K : Set E}

lemma large (μ : Measure E) [IsGaussian μ] :
    ∃ K : Set E, IsCompact K ∧ AbsConvex ℝ K ∧ 3/4 ≤ μ.real K := by
  obtain ⟨T,_,hc,ht⟩ := MeasurableSet.exists_isCompact_sdiff_lt (μ := μ) MeasurableSet.univ
    (measure_ne_top μ _) (ENNReal.ofReal_ne_zero_iff.mpr (show (0:ℝ) < 1/4 by norm_num))
  refine ⟨closedAbsConvexHull ℝ T,isCompact_closedAbsConvexHull_of_totallyBounded
    hc.totallyBounded,absConvex_convexClosedHull,?_⟩
  have h : μ.real Tᶜ ≤ 1/4 := by
    rw [Measure.real,← ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/4 by norm_num)]
    simpa [compl_eq_univ_sdiff] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ht.le
  rw [probReal_compl_eq_one_sub hc.measurableSet] at h
  exact le_trans (by linarith : 3/4 ≤ μ.real T) (measureReal_mono subset_closedAbsConvexHull)

lemma norm_pos (n : ℕ) : 0 < normThreshold 1 n :=
  lt_of_lt_of_le (show 0 < normThreshold 1 0 from one_pos)
    ((normThreshold_strictMono one_pos).monotone (Nat.zero_le n))

lemma dyadic (hm : (∫ x, id x ∂μ) = 0) (hc : IsCompact K) (hk : AbsConvex ℝ K)
    (hp : 3/4 ≤ μ.real K) (n : ℕ) :
    μ.real (normThreshold 1 n • K)ᶜ ≤ μ.real K * exp (-(2:ℝ)^n) := by
  induction n with
  | zero =>
    rw [normThreshold_zero,one_smul,probReal_compl_eq_one_sub hc.measurableSet,
      pow_zero,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (by linarith : 0 < μ.real K)
    rw [normThreshold_add_one]
    refine (step hm hc hk (norm_pos n).le).trans ?_
    refine (pow_le_pow_left₀ measureReal_nonneg ih 2).trans_eq ?_
    rw [mul_pow,pow_two (exp _),← exp_add,pow_succ]
    ring_nf

theorem tight (hm : (∫ x, id x ∂μ) = 0) {d : ℝ} (hd : 0 < d) :
    ∃ C : Set E, IsCompact C ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), μ.real {x | √(2*t) • x ∉ C} ≤ damp d t := by
  obtain ⟨T,hc,hk,hp⟩ := large μ
  let c := √(8*d*(1+√2)^2)
  have hcp : 0 < c := by unfold c; positivity
  have hce : c^2 = 8*d*(1+√2)^2 := sq_sqrt (by positivity)
  refine ⟨c • T,hc.smul c,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < c^2/2 by positivity))]
    with t (ht : 0 < t) (htt : t < c^2/2)
  let s := √(2*t)
  have hs : 0 < s := by unfold s; positivity
  have hse : s^2 = 2*t := sq_sqrt (by positivity)
  have hm' : normThreshold 1 0 < c/s := by
    rw [normThreshold_zero,lt_div_iff₀ hs,one_mul]
    nlinarith
  obtain ⟨n,hn,hN⟩ := (normThreshold_strictMono one_pos).exists_between_of_tendsto_atTop
    (tendsto_normThreshold_atTop one_pos) hm'
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((dyadic hm hc hk hp n).trans ?_)
  · intro x hx
    apply mt _ hx
    intro h
    have he := Set.smul_mem_smul_set (a := s) h
    rw [smul_smul] at he
    exact hk.1.smul_mono (by
      rw [Real.norm_of_nonneg (mul_nonneg hs.le (norm_pos n).le),Real.norm_of_nonneg hcp.le]
      exact ((lt_div_iff₀' hs).mp hn).le) he
  have hprob : μ.real T ≤ 1 := by simp
  refine (mul_le_of_le_one_left (exp_pos _).le hprob).trans (exp_le_exp.mpr ?_)
  have hn' := sq_normThreshold_add_one_le (a := 1) n
  rw [one_pow,one_mul,pow_add] at hn'
  have hsq := pow_le_pow_left₀ hcp.le ((div_le_iff₀ hs).mp hN) 2
  rw [mul_pow,hse,hce] at hsq
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ (show 0 < (1+√2)^2 by positivity)
  linarith only [hsq,mul_le_mul_of_nonneg_right hn' ht.le]

end Polygon.CornerRate.Tight
