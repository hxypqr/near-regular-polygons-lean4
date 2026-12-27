import Polygon.OrbitWordParamConeAgainst
import Polygon.OrbitWordParamConeOffImage
import Polygon.OrbitWordParamConeSmoothDelay

/-! # Uniform decay for the emitted tail after the corner has been passed -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable (W : Slab)

theorem blended_rapid {S : Set Rays} (hS : IsCompact S) {G : Rays × ℝ → ℝ → ℂ}
    (hG : ∀ z ∈ (S ×ˢ Icc (0:ℝ) 1) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry G) z) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ h p T : ℝ,
      |p/h|^j * ‖W.against (blend (fun v => G (z,v))) h p T‖ ≤ C := by
  obtain ⟨C,hC,he⟩ := W.against_rapid (hS.prod isCompact_Icc) hG j
  refine ⟨π*C,by positivity,fun z hz h p T => ?_⟩
  have hc : ContinuousOn (Function.uncurry (fun v => G (z,v))) (Icc 0 1 ×ˢ Icc W.lo W.hi) := by
    intro w hw
    exact ((hG ((z,w.1),w.2) ⟨⟨hz,hw.1⟩,hw.2⟩).continuousAt.comp
      (f:=fun y : ℝ × ℝ => ((z,y.1),y.2)) (by fun_prop)).continuousWithinAt
  have hw : Integrable Front.weight (volume.restrict (Ioc (0:ℝ) 1)) := Front.density.1
  rw [(W.against_blend hc _ _ _).2,←Front.density.2,←integral_mul_const,
    ←Real.norm_of_nonneg (by positivity : 0 ≤ |p/h|^j),←norm_smul,←integral_smul]
  apply norm_integral_le_of_norm_le (hw.mul_const C)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hp : 0 ≤ Front.weight v := by unfold Front.weight; positivity
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg
    (by positivity : 0 ≤ |p/h|^j),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he (z,v) ⟨hz,Ioc_subset_Icc_self hv⟩ _ _ _) hp

def delayed (z : Rays) (t : ℝ) :=
  Front.offset z.2.1 z.2.2 (t-(z.2.1+z.2.2))

def smoothPulse (F : Angle × ℝ → ℝ) (w : Rays × ℝ) (t : ℝ) : ℂ :=
  (√(w.1.2.1*w.1.2.2))⁻¹ • (F (w.1.1, delayed w.1 t * w.2) : ℂ)

variable {z : Rays} {F : Angle × ℝ → ℝ}

lemma delayed_nonneg (hr : 0 < z.2.1) (hs : 0 < z.2.2) {t : ℝ}
    (ht : z.2.1+z.2.2 < t) : 0 ≤ delayed z t := by
  rw [delayed,Front.offset,add_sub_cancel]
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) ht.le _)) (by positivity)

lemma smooth_pulse (hr : 0 < z.2.1) (hs : 0 < z.2.2) {t v : ℝ}
    (ht : z.2.1+z.2.2 < t) (hv : 0 ≤ v)
    (hf : ∀ q : ℝ, 0 ≤ q → ContDiffAt ℝ ∞ F (z.1,q)) :
    ContDiffAt ℝ ∞ (Function.uncurry (smoothPulse F)) ((z,v),t) := by
  let H := fun y : (Rays × ℝ) × ℝ => (y.1.1.1, delayed y.1.1 y.2*y.1.2)
  have hh : ContDiffAt ℝ ∞ H ((z,v),t) := by
    unfold H delayed Front.offset
    refine ContDiffAt.prodMk ?_ (ContDiffAt.mul (ContDiffAt.div ?_ ?_ ?_) ?_) <;>
      first | fun_prop | dsimp;positivity
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ((z,v),t)
    (f:=F ∘ H) ((hf _ (mul_nonneg (delayed_nonneg hr hs ht) hv)).comp
      (f:=H) ((z,v),t) hh)
  have hk : ContDiffAt ℝ ∞
      (fun y : (Rays × ℝ) × ℝ => (√(y.1.1.2.1*y.1.1.2.2))⁻¹) ((z,v),t) :=
    (ContDiffAt.sqrt (by fun_prop) (by dsimp;positivity)).inv (by dsimp;positivity)
  exact hk.smul hc

lemma lag_against (hr : 0 < z.2.1) (hs : 0 < z.2.2) (ht : z.2.1+z.2.2 < W.lo)
    (hf : ∀ q : ℝ, 0 ≤ q → F (z.1,q) = kernel z.1 q) (h p T : ℝ) :
    W.lag z.1.1 z.1.2 z.2.1 z.2.2 h p T =
      W.against (blend (fun v => smoothPulse F (z,v))) h p T := by
  rw [lag,against,intervalIntegral.integral_of_le W.ordered,←integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t h₁
  have ht' : z.2.1+z.2.2 < t := ht.trans h₁.1
  have he : blend (fun v => smoothPulse F (z,v)) t =
      (√(z.2.1*z.2.2))⁻¹ • blend (fun v => sample (z.1,z.2,v)) (t-(z.2.1+z.2.2)) := by
    rw [blend,blend,←integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    dsimp only [smoothPulse,sample]
    rw [hf _ (mul_nonneg (delayed_nonneg hr hs ht') hv.1.le),smul_comm]
    rfl
  dsimp only
  rw [CornerRate.Angle.Sommerfeld.diffractiveWave,CornerRate.Angle.Sommerfeld.launch,
    indicator_of_mem (mem_Ioi.mpr ht'),emitted_blend,he,Sector.Test.weight]
  ring

end Slab


end Polygon.Transfer.NormalForm.Cone
