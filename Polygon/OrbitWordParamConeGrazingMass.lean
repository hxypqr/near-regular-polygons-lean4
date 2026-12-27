import Polygon.OrbitWordParamConeDensityAgainst

/-! # The grazing singularity is confined to a uniformly L¹ angular density -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Hexagon.Packet.Front
open CornerRate.Angle.Sommerfeld

namespace Grazing
variable {u : Angle}

def mass (u : Angle) (q : ℝ) := exp (-q) * kernel u q / √q

def factor (u : Angle) := (-2:ℝ) / (4*π^2*κ u*√2)

lemma mass_eq (u : Angle) (q : ℝ) :
    mass u q = factor u * frontDensity (π/u.1) 1 (A u) (B u) q := by
  rw [mass,factor,frontDensity,kernel,κ,inv_div,one_mul]
  ring

lemma mass_meas (u : Angle) : Measurable (mass u) := by
  unfold mass kernel angularFactor arcosh
  fun_prop

lemma mass_bound (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Angle, a ≤ u.1 → u.1 ≤ π → ∀ d : ℝ,
      IntegrableOn (mass u) (Ioc (0:ℝ) d) ∧
      (∫ q in Ioc (0:ℝ) d, |mass u q|) ≤ K := by
  let R := 2 / (4*π^2*(a/π)*√2)
  refine ⟨R*(4*exp 1*(4*π)),by unfold R;positivity,fun u hu hw d => ?_⟩
  have hp := ha.trans_le hu
  have he : |factor u| ≤ R := by
    rw [factor,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<2),κ,abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have hi := front_integrable zero_lt_one (div_pos pi_pos hp) (A u) (B u)
  have hg : IntegrableOn (mass u) (Ioi (0:ℝ)) := by
    rw [show mass u = _ from funext (mass_eq u)]
    exact hi.const_mul _
  refine ⟨hg.mono_set Ioc_subset_Ioi_self,?_⟩
  refine (setIntegral_mono_set hg.abs (ae_of_all _ (fun _ => abs_nonneg _))
    (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)).trans ?_
  simp_rw [mass_eq,abs_mul]
  rw [integral_const_mul]
  exact mul_le_mul he (density_abs zero_lt_one ((one_le_div hp).mpr hw) (A u) (B u))
    (integral_nonneg fun _ => abs_nonneg _) (by unfold R;positivity)

lemma angular_zero (k α β : ℝ) : ContinuousAt (angularFactor α β k) 0 := by
  let H := fun q : ℝ => cosh (arcosh (1+q) / k)
  have hH : ContinuousAt H 0 := by
    have ht : ContinuousAt (fun q : ℝ => arcosh (1+q)) 0 := by
      unfold arcosh
      exact ContinuousAt.log (by fun_prop) (by simp)
    exact continuous_cosh.continuousAt.comp (ht.div_const _)
  have hv (a : ℝ) : ContinuousAt (fun q => sin a/(H q-cos a)) 0 := by
    by_cases ha : cos a = 1
    · have hs : sin a = 0 := by nlinarith [sin_sq_add_cos_sq a]
      simp only [hs,zero_div]
      exact continuousAt_const
    exact continuousAt_const.div (hH.sub continuousAt_const)
      (by simpa only [H,add_zero,arcosh_zero,zero_div,cosh_zero] using sub_ne_zero.mpr (Ne.symm ha))
  exact ((hv (α+β)).add (hv (α-β))).div (ContinuousAt.sqrt (by fun_prop)) (by norm_num)

lemma kernel_cont (hu : 0 < u.1) : ContinuousOn (kernel u) (Ici 0) := by
  intro q hq
  apply ContinuousAt.continuousWithinAt
  rcases (show 0 ≤ q from hq).eq_or_lt with rfl|hp
  · exact (continuousAt_const.mul (angular_zero (κ u) (A u) (B u))).div_const _
  exact (kernel_positive (x:=(u,q)) hu hp).continuousAt.comp
    (f:=fun z => (u,z)) (by fun_prop)

end Grazing


end Polygon.Transfer.NormalForm.Cone
