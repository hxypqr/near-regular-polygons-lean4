import Polygon.CapacityExtract

/-! Continuous cutoff tests on a moving side chart may vary with the
domain, provided they tend uniformly to the reference cutoff. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {μ : ProbabilityMeasure Ω}
    {he : ∀ i, 0 < (P i).energy 0} {φ : ℕ → ℕ}

lemma prob_diff (ν : Measure Ω) [IsProbabilityMeasure ν] (f g : C(Ω,ℝ)) :
    ‖(∫ a, (f a)^2 ∂ν) - (∫ a, (g a)^2 ∂ν)‖ ≤ ‖f^2 - g^2‖ := by
  have hi (u : C(Ω,ℝ)) : Integrable (fun a => (u a)^2) ν :=
    (u.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hi f) (hi g)]
  have hb : ∀ᵐ a ∂ν, ‖(f a)^2 - (g a)^2‖ ≤ ‖f^2 - g^2‖ :=
    Eventually.of_forall fun a => (f^2 - g^2).norm_coe_le_norm a
  simpa using norm_integral_le_of_norm_le_const hb

theorem LawsConverge.varying (h : LawsConverge D he φ μ)
    {F : ℕ → C(Ω,ℝ)} {f : C(Ω,ℝ)} (hf : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun i => (∫ a, (F i a)^2 ∂D.density ((P (φ i)).missing 0)) /
         (P (φ i)).energy 0) atTop (𝓝 (∫ a, (f a)^2 ∂(μ : Measure Ω))) := by
  let ν := fun i => D.law ((P (φ i)).missing 0) (he (φ i))
  have hl := ((hf.pow 2).sub_const (f^2)).norm
  rw [sub_self,norm_zero] at hl
  have ht : Tendsto (fun i => (∫ a, (F i a)^2 ∂(ν i : Measure Ω)) -
      (∫ a, (f a)^2 ∂(ν i : Measure Ω))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => prob_diff (ν i) (F i) f) hl)
  have hv := ht.add (h f)
  rw [zero_add] at hv
  refine hv.congr' (Eventually.of_forall fun i => ?_)
  change (∫ a, (F i a)^2 ∂(ν i : Measure Ω)) - (∫ a, (f a)^2 ∂(ν i : Measure Ω)) +
    (∫ a, (f a)^2 ∂(ν i : Measure Ω)) = _
  rw [sub_add_cancel]
  change (∫ a, (F i a)^2 ∂(ENNReal.ofReal ((P (φ i)).energy 0)⁻¹ •
    D.density ((P (φ i)).missing 0))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (he _).le),
    smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

end Polygon.Capacity
