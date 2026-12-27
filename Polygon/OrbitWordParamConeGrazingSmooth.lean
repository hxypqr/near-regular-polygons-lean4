import Polygon.OrbitWordParamConeGrazingSplit

/-! # Both regularized factors are smooth across all angle regions -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Grazing
open Slab
variable {z : Rays} {q t : ℝ} (χ : ContDiffBump (0:ℝ))

def outer (w : Rays × ℝ) (t : ℝ) := smoothPulse (Function.uncurry (high χ)) w t

def innerPart (w : Rays × ℝ) (t : ℝ) : ℂ :=
  (√(w.1.2.1*w.1.2.2))⁻¹ • (low χ (delayed w.1 t) w.2 : ℂ)

lemma outer_smooth (hw : 0 < z.1.1) (hr : 0 < z.2.1) (hs : 0 < z.2.2)
    (ht : z.2.1+z.2.2 < t) (hq : 0 ≤ q) :
    ContDiffAt ℝ ∞ (Function.uncurry (outer χ)) ((z,q),t) :=
  smooth_pulse hr hs ht hq (fun _ hv => high_smooth χ hw hv)

lemma inner_smooth (hr : 0 < z.2.1) (hs : 0 < z.2.2)
    (hq : q < delayed z t) :
    ContDiffAt ℝ ∞ (Function.uncurry (innerPart χ)) ((z,q),t) := by
  let H := fun y : (Rays × ℝ) × ℝ => delayed y.1.1 y.2-y.1.2
  have hh : ContDiffAt ℝ ∞ H ((z,q),t) := by
    unfold H delayed Front.offset
    refine ContDiffAt.sub (ContDiffAt.div ?_ ?_ ?_) ?_ <;>
      first | fun_prop | dsimp;positivity
  have h₁ : 0 < H ((z,q),t) := sub_pos.mpr hq
  have h₂ : ContDiffAt ℝ ∞ (fun y : (Rays × ℝ) × ℝ => exp y.1.2 * χ y.1.2 / √(H y))
      ((z,q),t) :=
    ContDiffAt.div (by have : ContDiff ℝ ∞ χ := χ.contDiff;fun_prop) (hh.sqrt h₁.ne') (sqrt_pos.mpr h₁).ne'
  have hk : ContDiffAt ℝ ∞
      (fun y : (Rays × ℝ) × ℝ => (√(y.1.1.2.1*y.1.1.2.2))⁻¹) ((z,q),t) :=
    (ContDiffAt.sqrt (by fun_prop) (by dsimp;positivity)).inv (by dsimp;positivity)
  exact hk.smul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h₂)


lemma smul_average (f : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) :
    (∫ q in Ioc a b, f q • c • (g q : ℂ)) = c • (↑(∫ q in Ioc a b, f q * g q) : ℂ) := by
  rw [← integral_complex_ofReal,← integral_smul]
  apply integral_congr_ae
  filter_upwards with q
  rw [smul_comm,Complex.ofReal_mul]
  exact congrArg (fun v : ℂ => c • v) Complex.real_smul

lemma complex_split (hw : 0 < z.1.1) (hq : χ.rOut < delayed z t) :
    blend (fun v => smoothPulse (Function.uncurry kernel) (z,v)) t =
      (∫ q in Ioc (0:ℝ) χ.rOut, mass z.1 q • innerPart χ (z,q) t) +
      (∫ v in Ioc (0:ℝ) 1, Front.weight v • outer χ (z,v) t) := by
  unfold blend outer innerPart smoothPulse
  simp only [Function.uncurry_apply_pair]
  rw [smul_average,smul_average,smul_average]
  rw [← smul_add,← Complex.ofReal_add]
  exact congrArg (fun y : ℝ => (√(z.2.1*z.2.2))⁻¹ • (y : ℂ)) (split χ hw hq)

end Grazing


end Polygon.Transfer.NormalForm.Cone
