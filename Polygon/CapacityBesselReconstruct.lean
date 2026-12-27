import Polygon.CapacityBesselMatches

/-! Reconstruction of a continuous angular slice when its sine
coefficients are summable, as holds strictly inside a sector. -/

noncomputable section
namespace Polygon.Capacity.Arc
open MeasureTheory Set Filter Topology Real

private theorem scaled_ae {f : ℝ → ℝ} (hf : Continuous f) {g : ℝ → ℝ}
    (hg : ∀ x, HasSum (fun n => coeff f n * basis n x) (g x)) :
    (fun t => f (π*t)) =ᵐ[Unit.μ] fun t => g (π*t) := by
  let v : Unit.Space := (Unit.scaled_mem hf).toLp _
  have hv : ⇑v =ᵐ[Unit.μ] fun t => f (π*t) := (Unit.scaled_mem hf).coeFn_toLp
  have hs : Tendsto (Unit.partialSum f) atTop (𝓝 v) := by
    unfold Unit.partialSum
    simp_rw [Unit.scaled_coeff hv]
    exact (Unit.expansion v).tendsto_sum_nat
  obtain ⟨s,hm,hh⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have he : ∀ᵐ t ∂Unit.μ, ∀ n,
      Unit.partialSum f n t = sineSum (coeff f) n (π*t) :=
    ae_all_iff.mpr (Unit.partialSum_ae f)
  filter_upwards [hv,hh,he] with t ht hh he
  rw [← ht]
  apply tendsto_nhds_unique hh
  apply ((hg (π*t)).tendsto_sum_nat.comp hm.tendsto_atTop).congr'
  exact Eventually.of_forall fun n => (he (s n)).symm

theorem reconstruct {f : ℝ → ℝ} (hf : Continuous f) (hs : Summable (coeff f))
    {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    HasSum (fun n => coeff f n * basis n θ) (f θ) := by
  let g (x : ℝ) := ∑' n, coeff f n * basis n x
  have hbound (n) (x : ℝ) : ‖coeff f n * basis n x‖ ≤ ‖coeff f n‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  have hc : Continuous g := continuous_tsum
    (fun n => continuous_const.mul (continuous_basis n)) hs.norm hbound
  have hg (x : ℝ) : HasSum (fun n => coeff f n * basis n x) (g x) :=
    (Summable.of_norm_bounded hs.norm (fun n => hbound n x)).hasSum
  have he := scaled_ae hf hg
  rw [Unit.μ,restrict_Ioo_eq_restrict_Icc] at he
  have ht : θ / π ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hθ.1 pi_pos.le, (div_le_one pi_pos).mpr hθ.2⟩
  have eq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one he
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ht
  change f (π * (θ/π)) = g (π * (θ/π)) at eq
  rw [mul_div_cancel₀ _ pi_ne_zero] at eq
  rw [eq]
  exact hg _

end Polygon.Capacity.Arc
