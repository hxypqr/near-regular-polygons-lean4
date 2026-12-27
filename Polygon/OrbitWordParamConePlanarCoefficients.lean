import Polygon.OrbitWordParamConePlanarSymbol

/-! # Exact smooth-coefficient expansion, valid to all orders in the distance -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Panel

variable (W : Slab)

def slow (s D : ℝ) : ℂ := ↑(2/(π*√(2*D+s^2)) : ℝ)
def slowA (s D : ℝ) := -deriv W.strip (D+s^2) * slow s D
def slowB (s D : ℝ) := -Complex.I * W.strip (D+s^2) * slow s D

lemma slow_smooth (b : ℝ) : Smooth b slow := by
  intro z hz
  have hp : 0 < z.2 := hz.2
  have h₁ : 0 < 2*z.2+z.1^2 := by positivity
  have h₂ : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => 2/(π*√(2*v.2+v.1^2))) z :=
    ContDiffAt.div contDiffAt_const (contDiffAt_const.mul
      (ContDiffAt.sqrt (by fun_prop) h₁.ne')) (mul_pos pi_pos (sqrt_pos.mpr h₁)).ne'
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z h₂

lemma slowA_smooth (b : ℝ) : Smooth b W.slowA := by
  intro z hz
  have hd : ContDiff ℝ ∞ (deriv W.strip) := (contDiff_infty_iff_deriv.mp W.strip_smooth).2
  exact (hd.contDiffAt.comp z (f:=fun v : ℝ × ℝ => v.2+v.1^2)
    (by fun_prop)).neg.mul (slow_smooth b z hz)

lemma slowB_smooth (b : ℝ) : Smooth b W.slowB := by
  intro z hz
  exact (contDiffAt_const.mul (W.strip_smooth.contDiffAt.comp z
    (f:=fun v : ℝ × ℝ => v.2+v.1^2) (by fun_prop))).mul (slow_smooth b z hz)

lemma planeProfile_eq (D ξ s : ℝ) :
    W.planeProfile (D,ξ) s = Panel.radial W.slowA W.slowB ξ D s := by
  have h₁ := (W.strip_smooth.differentiable (by simp) (D+s^2)).hasDerivAt
  have h₂ := ((((hasDerivAt_id' (D+s^2)).sub_const D).const_mul ξ).ofReal_comp.mul_const Complex.I).cexp
  have he : deriv (W.planarPacket (D,ξ)) (D+s^2) = _ := (h₁.mul h₂).deriv
  unfold planeProfile Panel.radial slowA slowB slow phase
  dsimp only
  rw [he]
  simp only [add_sub_cancel_left,mul_one]
  ring

theorem distance_derivatives (j : ℕ) :
    ∃ u v : Coeff, Smooth (√W.hi) u ∧ Smooth (√W.hi) v ∧ ∀ ξ D : ℝ, 0 < D →
      iteratedDeriv j (fun d => W.planeAmplitude d ξ) D = radialInt (√W.hi) u v ξ D := by
  obtain ⟨u,v,hu,hv,hh⟩ := radial_derivatives (W.slowA_smooth (√W.hi))
    (W.slowB_smooth _) j
  refine ⟨u,v,hu,hv,fun ξ D hD => ?_⟩
  have he : (fun d => W.planeAmplitude d ξ) =ᶠ[𝓝 D] radialInt (√W.hi) W.slowA W.slowB ξ := by
    filter_upwards [eventually_gt_nhds hD] with z hz
    rw [W.plane_integral (z:=(z,ξ)) hz,radialInt]
    simp only [planeProfile_eq]
  exact (he.iteratedDeriv_eq j).trans (hh ξ D hD)

end Slab


end Polygon.Transfer.NormalForm.Cone
