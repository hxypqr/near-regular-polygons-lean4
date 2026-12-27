import Polygon.OrbitRoutePulse
import Polygon.OrbitRouteBlend

/-! # Smooth delay profiles on compact strict sheets and their initial values -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Metric Hexagon.Packet
open scoped ContDiff
open CornerRate.Angle.Sommerfeld (emitted)
variable {T d : ℝ} {U : Set Rays} {F : Angle × ℝ → ℝ} {z : Rays} {v t : ℝ}

def smoothDelay (F : Angle × ℝ → ℝ) (w : Rays × ℝ) (t : ℝ) : ℂ :=
  (√(w.1.2.1*w.1.2.2))⁻¹ • (F (w.1.1,Front.offset w.1.2.1 w.1.2.2 t*w.2) : ℂ)

def baseValue (z : Rays) : ℂ := (√(z.2.1*z.2.2))⁻¹ • (kernel z.1 0 : ℂ)

lemma offset_pos (hr : 0 < z.2.1) (hs : 0 < z.2.2) (ht : 0 ≤ t) :
    0 ≤ Front.offset z.2.1 z.2.2 t := by
  unfold Front.offset
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right ht) _)) (by positivity)

lemma smooth_delay (hr : 0 < z.2.1) (hs : 0 < z.2.2) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hf : ∀ q : ℝ, 0 ≤ q → ContDiffAt ℝ ∞ F (z.1,q)) :
    ContDiffAt ℝ ∞ (Function.uncurry (smoothDelay F)) ((z,v),t) := by
  let H := fun y : (Rays × ℝ) × ℝ =>
    (y.1.1.1,Front.offset y.1.1.2.1 y.1.1.2.2 y.2*y.1.2)
  have hh : ContDiffAt ℝ ∞ H ((z,v),t) := by
    unfold H Front.offset
    refine ContDiffAt.prodMk ?_ (ContDiffAt.mul (ContDiffAt.div ?_ ?_ ?_) ?_) <;>
      first | fun_prop | dsimp;positivity
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ((z,v),t)
    (f:=F ∘ H) ((hf _ (mul_nonneg (offset_pos hr hs ht) hv)).comp
      (f:=H) ((z,v),t) hh)
  have hk : ContDiffAt ℝ ∞
      (fun y : (Rays × ℝ) × ℝ => (√(y.1.1.2.1*y.1.1.2.2))⁻¹) ((z,v),t) :=
    (ContDiffAt.sqrt (by fun_prop) (by dsimp;positivity)).inv (by dsimp;positivity)
  exact hk.smul hc

lemma blend_delay (hr : 0 < z.2.1) (hs : 0 < z.2.2) (ht : 0 ≤ t)
    (hf : ∀ q : ℝ, 0 ≤ q → F (z.1,q) = kernel z.1 q) :
    blend (fun v => smoothDelay F (z,v)) t =
      (emitted z.1.1 z.1.2 z.2.1 z.2.2 t : ℂ) := by
  rw [emitted_blend,blend,blend,←integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  dsimp only [smoothDelay,sample]
  rw [hf _ (mul_nonneg (offset_pos hr hs ht) hv.1.le),smul_comm]

open Hexagon.Packet.Front (response tail)

lemma StrictBand.profiles (H : StrictBand T d U) (W : Slab) :
    ∃ A : Rays × ℝ → ℝ → ℂ,
      (∀ x ∈ (U ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 W.hi,
        ContDiffAt ℝ ∞ (Function.uncurry A) x) ∧
      (∀ z ∈ U, ∀ v, A (z,v) 0 = baseValue z) ∧
      ∀ z ∈ U, ∀ h p t : ℝ, W.delay z h p t = phase (p/h*(z.2.1+z.2.2-t)) *
        response (blend fun v => A (z,v)) W.hi (W.translate (z.2.1+z.2.2)) (p/h) := by
  obtain ⟨F,hF⟩ := H.smooth
  refine ⟨smoothDelay F,?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,hr,hs⟩ := H.valid _ hx.1.1
    exact smooth_delay hr hs hx.2.1 hx.1.2.1 (fun q hq => (hF _ hx.1.1 q hq).1)
  · intro z hz v
    simp [smoothDelay,Front.offset,baseValue,(hF z hz 0 le_rfl).2]
  intro z hz h p t
  obtain ⟨_,hr,hs⟩ := H.valid _ hz
  rw [W.delay_response z (by positivity)]
  congr 1
  unfold response
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr'
  rw [uIcc_of_le (W.pos.trans_le W.ordered).le] at hr'
  dsimp only
  rw [blend_delay hr hs hr'.1 (fun q hq => (hF z hz q hq).2)]

end Polygon.Transfer.NormalForm.Cone.Slab
