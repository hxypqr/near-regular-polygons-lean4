import Polygon.OrbitWordParamConeRapid
import Polygon.OrbitWordParamConeGateSum

/-! # Removal of every earlier geometrical image by integration by parts -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

open Angle.Sommerfeld
namespace Slab
variable (W : Slab) {D L : ℝ}

def directField (D t : ℝ) := (direct D t : ℂ)

lemma direct_smooth (hd : 0 ≤ D) (ht : D < T) :
    ContDiffAt ℝ ∞ (Function.uncurry directField) (D,T) := by
  have hp : 0 < T^2 - D^2 := by nlinarith
  change ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 
    Complex.ofRealCLM (1/(π*√(p.2^2-p.1^2)))) (D,T)
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp (D,T)
  refine ContDiffAt.div contDiffAt_const (contDiffAt_const.mul
    ((show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2^2-p.1^2) (D,T) by fun_prop).sqrt hp.ne')) ?_
  exact (mul_pos pi_pos (sqrt_pos.mpr hp)).ne'

lemma direct_action (hd : 0 ≤ D) (hD : D < W.lo) (h p T : ℝ) :
    (W.test h p T).action (geometricWave D) =
      W.integral (deriv (directField D) * W.χ) (p/h) T := by
  let J := W.test h p T
  have hf (t : ℝ) (ht : t ∈ uIcc W.lo W.hi) : ContDiffAt ℝ ∞ (directField D) t := by
    rw [uIcc_of_le W.ordered] at ht
    exact (direct_smooth hd (hD.trans_le ht.1)).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hc : ContinuousOn (deriv (directField D)) (uIcc W.lo W.hi) :=
    fun t ht => (((hf t ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=W.lo) (b:=W.hi)
    (fun t ht => ((hf t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t _ => (J.smooth.differentiable (by simp) t).hasDerivAt)
    hc.intervalIntegrable ((J.smooth.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hl : J.φ W.lo = 0 := J.left
  have hr : J.φ W.hi = 0 := J.right
  rw [hl,hr,mul_zero,mul_zero,sub_zero,zero_sub] at he

  calc
    _ = -(∫ t in W.lo..W.hi, directField D t * deriv J.φ t) := by
      rw [Sector.Test.action,intervalIntegral.integral_of_le W.ordered,← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' : D < t := hD.trans ht.1
      dsimp only
      rw [geometricWave,launch,indicator_of_mem (mem_Ioi.mpr ht'),Sector.Test.weight]
      unfold J directField
      ring
    _ = _ := by
      rw [he,neg_neg]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [J,test,Pi.mul_apply]
      ring

theorem direct_rapid (hL : L < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Icc (0:ℝ) L, ∀ h p T : ℝ,
      |p/h|^j * ‖(W.test h p T).action (geometricWave D)‖ ≤ C := by
  let F (D : ℝ) := deriv (directField D) * W.χ
  have hc : ∀ z ∈ Icc (0:ℝ) L ×ˢ Icc W.lo W.hi, ContDiffAt ℝ ∞ (Function.uncurry F) z := by
    intro z hz
    exact (partial_smooth (direct_smooth hz.1.1 (hz.1.2.trans_lt (hL.trans_le hz.2.1)))).mul
      (W.smooth.contDiffAt.comp z (f:=Prod.snd) contDiff_snd.contDiffAt)
  have hv (t : ℝ) (hv : W.χ =ᶠ[𝓝 t] fun _ => 0) (D : ℝ) (_ : D ∈ Icc (0:ℝ) L) :
      F D =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hv] with y hy
    rw [show F D y = deriv (directField D) y * W.χ y from rfl,hy,mul_zero]
  obtain ⟨C,hC,h⟩ := W.rapid isCompact_Icc hc (hv _ W.left) (hv _ W.right) j
  refine ⟨C,hC,fun D hD u p T => ?_⟩
  rw [W.direct_action hD.1 (hD.2.trans_lt hL)]
  exact h D hD _ _

end Slab

end Polygon.Transfer.NormalForm.Cone
