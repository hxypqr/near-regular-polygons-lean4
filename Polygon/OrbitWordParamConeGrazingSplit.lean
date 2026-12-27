import Polygon.OrbitWordParamConeGrazingMass

/-! # Splitting the angular convolution at a fixed small positive distance -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Hexagon.Packet.Front
open CornerRate.Angle.Sommerfeld

namespace Grazing
variable {u : Angle} {Q : ℝ} (χ : ContDiffBump (0:ℝ))

def high (u : Angle) (q : ℝ) := (1-χ q) * kernel u q

def low (Q q : ℝ) := exp q * χ q / √(Q-q)

lemma high_smooth {x : Angle × ℝ} (hu : 0 < x.1.1) (hq : 0 ≤ x.2) :
    ContDiffAt ℝ ∞ (Function.uncurry (high χ)) x := by
  rcases hq.eq_or_lt with he|he
  · have hz : Function.uncurry (high χ) =ᶠ[𝓝 x] fun _ => 0 := by
      have H : Tendsto Prod.snd (𝓝 x) (𝓝 (0:ℝ)) := he.symm ▸ continuous_snd.tendsto x
      filter_upwards [H (Metric.closedBall_mem_nhds _ χ.rIn_pos)] with z hz
      rw [Function.uncurry,high,χ.one_of_mem_closedBall hz,sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  exact (contDiffAt_const.sub (χ.contDiff.contDiffAt.comp x
    (f:=Prod.snd) contDiff_snd.contDiffAt)).mul (kernel_positive hu he)

lemma weight_data {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (hq : 0 < Q) :
    IntegrableOn (fun v => Front.weight v * f (Q*v)) (Ioc (0:ℝ) 1) := by
  have hk : ContinuousOn (fun v => f (Q*v)) (Icc (0:ℝ) 1) :=
    hc.comp (continuous_const.mul continuous_id).continuousOn
      (fun v hv => mul_nonneg hq.le hv.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  have hw : Integrable Front.weight (volume.restrict (Ioc (0:ℝ) 1)) := Front.density.1
  exact hw.mul_bdd ((hk.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hv => hC _ (Ioc_subset_Icc_self hv))

lemma low_identity (hq : χ.rOut < Q) (u : Angle) :
    CornerRate.Angle.Sommerfeld.average (fun q => χ q * kernel u q) Q =
      ∫ q in Ioc (0:ℝ) χ.rOut, mass u q * low χ Q q := by
  have h := collapse 0 (fun q => χ q * kernel u q) (χ.rOut_pos.trans hq)
  simp only [zero_mul,neg_zero,exp_zero,one_mul] at h
  rw [←h,← integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with q
  by_cases ht : q ∈ Ioc (0:ℝ) χ.rOut
  · rw [indicator_of_mem ht,indicator_of_mem (show q ∈ Ioc (0:ℝ) Q from
      ⟨ht.1,ht.2.trans hq.le⟩)]
    rw [mass,low,pulse,pulse]
    simp only [zero_mul,neg_zero,exp_zero,one_mul,exp_neg]
    field_simp
  rw [indicator_of_notMem ht]
  by_cases hv : q ∈ Ioc (0:ℝ) Q
  · have he : χ.rOut < q := lt_of_not_ge fun he => ht ⟨hv.1,he⟩
    have hd : χ.rOut ≤ dist q 0 := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hv.1]
      exact he.le
    rw [indicator_of_mem hv]
    simp [pulse,χ.zero_of_le_dist hd]
  rw [indicator_of_notMem hv]

lemma split (hu : 0 < u.1) (hq : χ.rOut < Q) :
    CornerRate.Angle.Sommerfeld.average (kernel u) Q =
      (∫ q in Ioc (0:ℝ) χ.rOut, mass u q * low χ Q q) +
      CornerRate.Angle.Sommerfeld.average (high χ u) Q := by
  have hm : ContinuousOn (fun q => χ q * kernel u q) (Ici 0) :=
    (show ContDiff ℝ ∞ χ from χ.contDiff).continuous.continuousOn.mul (kernel_cont hu)
  have hh : ContinuousOn (high χ u) (Ici 0) :=
    (continuous_const.sub (show ContDiff ℝ ∞ χ from χ.contDiff).continuous).continuousOn.mul (kernel_cont hu)
  rw [← low_identity χ hq,CornerRate.Angle.Sommerfeld.average,
    CornerRate.Angle.Sommerfeld.average,CornerRate.Angle.Sommerfeld.average,
    ← integral_add (weight_data hm (χ.rOut_pos.trans hq))
      (weight_data hh (χ.rOut_pos.trans hq))]
  apply integral_congr_ae
  filter_upwards with v
  unfold high
  ring

end Grazing


end Polygon.Transfer.NormalForm.Cone
