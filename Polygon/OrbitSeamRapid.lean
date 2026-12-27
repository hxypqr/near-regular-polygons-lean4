import Polygon.OrbitSeamGain

/-! # Rapid decay of noncritical patches, uniform in the shape direction -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FastPatch
open Filter Topology Real Set MeasureTheory Hexagon.Packet
open scoped ContDiff
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} {U P : Set W} {φ : W → E → ℝ} {a : W → E → ℂ}
    {d : E}

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {w : W} {h : ℝ}

theorem uniform (ho : IsOpen U) (hk : IsCompact K)
    (hp : regular U K φ d) (hP : IsCompact P) (hu : P ⊆ U) (N : ℕ)
    (ha : symbol U K a) :
    ∃ M : ℝ, ∀ w ∈ P, ∀ h : ℝ, 0 < h →
      ‖∫ x, osc (φ w) h x * a w x‖ ≤ M * h^N := by
  induction N generalizing a with
  | zero =>
    have hc : ContinuousOn (Function.uncurry a) (P ×ˢ K) := fun z hz =>
      (ha.1 _ (hu hz.1) _ trivial).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := (hP.prod hk).exists_bound_of_continuousOn hc
    let g := K.indicator (fun _ => B)
    have hg : Integrable g := (integrableOn_const hk.measure_lt_top.ne).integrable_indicator
      hk.measurableSet
    refine ⟨∫ x, g x,fun w hw h _ => ?_⟩
    rw [pow_zero,mul_one]
    apply norm_integral_le_of_norm_le hg
    filter_upwards with y
    rw [norm_mul,osc,norm_phase,one_mul]
    by_cases hy : y ∈ K
    · rw [show g y = B from indicator_of_mem hy _]
      exact hB (w,y) ⟨hw,hy⟩
    have hz : a w y = 0 := by_contra fun ht => hy (ha.2 w (hu hw) (subset_tsupport _ ht))
    simp [hz,g,hy]
  | succ N ih =>
    obtain ⟨M,hM⟩ := ih ((ha.quotient ho hk.isClosed hp).deriv d)
    refine ⟨M,fun w hw h hh => ?_⟩
    rw [one_power ha ho hk hp (hu hw) hh]
    exact (mul_le_mul_of_nonneg_left (hM w hw h hh) hh.le).trans_eq (by ring)

structure Patch (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  φ : ℝ × ℝ → E → ℝ
  a : ℝ × ℝ → E → ℂ
  d : E
  loss : ℝ
  δ : ℝ
  pos : 0 < δ
  K : Set E
  compact : IsCompact K
  smooth : symbol (CornerPlan.slab δ) K a
  away : regular (CornerPlan.slab δ) K φ d

def Patch.field (B : Patch E) (h s : ℝ) (y : E) :=
  h ^ (-B.loss) • (osc (B.φ (h,s)) h y * B.a (h,s) y)

omit [FiniteDimensional ℝ E] in
lemma Patch.integrable (B : Patch E) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, Integrable (B.field h s) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (half_pos B.pos)).filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) hu s hs
  exact (B.smooth.int (w:=(h,s)) B.compact B.away
    (CornerPlan.slab_small B.pos ⟨⟨hh.le,hu⟩,hs⟩) h).smul (h ^ (-B.loss))

theorem Patch.rapid (B : Patch E) (q : ℝ) :
    Rate q (fun h s => ∫ y, B.field h s y) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (q+B.loss)
  obtain ⟨M,hM⟩ := uniform (isOpen_Ioo.prod isOpen_Ioo) B.compact B.away
    (isCompact_Icc.prod isCompact_Icc) (CornerPlan.slab_small B.pos) N B.smooth
  apply Rate.lower (q := -B.loss + N) _ (by linarith)
  refine ⟨M,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (half_pos B.pos)).filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) hv s hs
  unfold field
  rw [integral_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ h ^ (-B.loss)),
    Real.rpow_add hh,Real.rpow_natCast,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hM (h,s) ⟨⟨hh.le,hv⟩,hs⟩ h hh) (by positivity)

end Polygon.Transfer.NormalForm.Sectors.FastPatch
