import Polygon.OrbitWordParamConeGrazingSheets

/-! # Radial rescaling of the angular density at the apex -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Hexagon.Packet.Front
open CornerRate.Angle.Sommerfeld

namespace Apex
open Grazing
variable {u : Angle}

def density (u : Angle) (τ : ℝ) (q : ℝ) := exp (-(τ*q)) * kernel u q / √q


lemma density_eq (u : Angle) (τ : ℝ) (q : ℝ) :
    density u τ q = Grazing.factor u * frontDensity (π/u.1) τ (A u) (B u) q := by
  rw [density,Grazing.factor,frontDensity,kernel,κ,inv_div]
  ring

lemma density_meas (u : Angle) (τ : ℝ) : Measurable (density u τ) := by
  unfold density kernel angularFactor arcosh
  fun_prop

lemma density_bound (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Angle, a ≤ u.1 → u.1 ≤ π → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ d : ℝ,
      IntegrableOn (density u τ) (Ioc (0:ℝ) d) ∧
      (∫ q in Ioc (0:ℝ) d, |density u τ q|) ≤ K := by
  let R := 2 / (4*π^2*(a/π)*√2)
  refine ⟨R*(4*exp 1*(4*π)),by unfold R;positivity,fun u hu hw τ hτ hτ' d => ?_⟩
  have hp := ha.trans_le hu
  have he : |Grazing.factor u| ≤ R := by
    rw [Grazing.factor,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<2),κ,abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have hi := front_integrable hτ (div_pos pi_pos hp) (A u) (B u)
  have hg : IntegrableOn (density u τ) (Ioi (0:ℝ)) := by
    rw [show density u τ = _ from funext (density_eq u τ)]
    exact hi.const_mul _
  refine ⟨hg.mono_set Ioc_subset_Ioi_self,?_⟩
  refine (setIntegral_mono_set hg.abs (ae_of_all _ (fun _ => abs_nonneg _))
    (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)).trans ?_
  simp_rw [density_eq,abs_mul]
  rw [integral_const_mul]
  have hβ : (∫ q in Ioi (0:ℝ), |frontDensity (π/u.1) τ (A u) (B u) q|) ≤ 4*exp 1*(4*π) := by
    refine (density_abs hτ ((one_le_div hp).mpr hw) (A u) (B u)).trans ?_
    gcongr
  exact mul_le_mul he hβ
    (integral_nonneg fun _ => abs_nonneg _) (by unfold R;positivity)


variable (χ : ContDiffBump (0:ℝ)) {τ Q : ℝ}
def localTerm (D E : ℝ) := exp E * χ E / √(D-E)

lemma local_eq (ht : 0 < τ) (hq : χ.rOut < τ*Q) (u : Angle) :
    (√τ)⁻¹ * CornerRate.Angle.Sommerfeld.average (fun q => χ (τ*q) * kernel u q) Q =
      ∫ q in Ioc (0:ℝ) (χ.rOut/τ), density u τ q * localTerm χ (τ*Q) (τ*q) := by
  have hQ : χ.rOut/τ < Q := (div_lt_iff₀ ht).mpr (by rwa [mul_comm])
  have h := collapse 0 (fun q => χ (τ*q) * kernel u q)
    ((div_pos χ.rOut_pos ht).trans hQ)
  simp only [zero_mul,neg_zero,exp_zero,one_mul] at h
  rw [←h,← integral_Ioc_eq_integral_Ioo,← integral_const_mul,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hx : q ∈ Ioc (0:ℝ) (χ.rOut/τ)
  · rw [indicator_of_mem hx,indicator_of_mem (show q ∈ Ioc (0:ℝ) Q from
      ⟨hx.1,hx.2.trans hQ.le⟩)]
    rw [density,localTerm,CornerRate.Angle.Sommerfeld.pulse,CornerRate.Angle.Sommerfeld.pulse]
    simp only [zero_mul,neg_zero,exp_zero,one_mul,exp_neg,←mul_sub,sqrt_mul ht.le]
    field_simp
  rw [indicator_of_notMem hx]
  by_cases hv : q ∈ Ioc (0:ℝ) Q
  · have he : χ.rOut/τ < q := lt_of_not_ge fun he => hx ⟨hv.1,he⟩
    have hd : χ.rOut ≤ dist (τ*q) 0 := by
      rw [Real.dist_eq,sub_zero,abs_of_pos (mul_pos ht hv.1),mul_comm]
      exact ((div_lt_iff₀ ht).mp he).le
    rw [indicator_of_mem hv]
    simp [CornerRate.Angle.Sommerfeld.pulse,χ.zero_of_le_dist hd]
  rw [indicator_of_notMem hv]

lemma split (hu : 0 < u.1) (ht : 0 < τ) (hq : χ.rOut < τ*Q) :
    (√τ)⁻¹ * CornerRate.Angle.Sommerfeld.average (kernel u) Q =
      (∫ q in Ioc (0:ℝ) (χ.rOut/τ), density u τ q * localTerm χ (τ*Q) (τ*q)) +
      (√τ)⁻¹ * CornerRate.Angle.Sommerfeld.average (fun q =>
        (1-χ (τ*q)) * kernel u q) Q := by
  have hQ : 0 < Q := pos_of_mul_pos_right (χ.rOut_pos.trans hq) ht.le
  have hc : Continuous (fun q => χ (τ*q)) :=
    (show ContDiff ℝ ∞ χ from χ.contDiff).continuous.comp (continuous_const.mul continuous_id)
  have hm : ContinuousOn (fun q => χ (τ*q) * kernel u q) (Ici 0) := hc.continuousOn.mul (kernel_cont hu)
  have hh : ContinuousOn (fun q => (1-χ (τ*q)) * kernel u q) (Ici 0) := (continuous_const (y:=(1:ℝ)) |>.sub hc).continuousOn.mul (kernel_cont hu)
  rw [← local_eq χ ht hq,← mul_add,CornerRate.Angle.Sommerfeld.average,
    CornerRate.Angle.Sommerfeld.average,CornerRate.Angle.Sommerfeld.average,
    ← integral_add (weight_data hm hQ) (weight_data hh hQ)]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  ring

end Apex


end Polygon.Transfer.NormalForm.Cone
