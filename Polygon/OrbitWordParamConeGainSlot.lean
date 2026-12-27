import Polygon.OrbitWordParamConeGainFront
import Polygon.OrbitHexWaveSommerfeldSlotBare

/-! # Signed direct images approximate the true normalized slot in strict sectors -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Spectral
variable (W : Slab) {C : Cutoff} {D : ℝ}

open Sector Angle.Sommerfeld

lemma freq_planar (hc : Away C) (hd : 0 ≤ D) (h T : ℝ) :
    Integrable (fun p => (C.chi 3 p : ℂ) * (√h : ℂ) * W.planar D h p T) := by
  obtain ⟨M,hM,he⟩ := W.planar_cost
  have hf : HasCompactSupport (C.chi 3) := C.band.compact.mul_right
  have hg : Integrable (fun p => |C.chi 3 p| * √h * (M * (1+|p/h|))) := by
    have := (smooth_chi hc).continuous
    exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport hf.abs.mul_right.mul_right
  have hp : Measurable (fun p => W.planar D h p T) :=
    W.planar_meas measurable_const measurable_id h T
  refine hg.mono' (((Complex.continuous_ofReal.measurable.comp
    (smooth_chi hc).continuous.measurable).mul_const _).mul hp).aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (he _ hd _ _ _) (by positivity)

def directBand (C : Cutoff) (w ψ r s h T : ℝ) :=
  ∑ j ∈ illuminated w ψ, W.testedPlane C (imageDistance r s (ψ + 2*j*w)) h T

lemma testedRay_eq (hc : Away C) (hw : w ∈ Ioc (0:ℝ) π) (hr : 0 < r) (hs : 0 < s)
    (ψ h T : ℝ) :
    Integrable (fun p => (C.chi 3 p : ℂ) * (√h : ℂ) * W.radialRay w ψ r s h p T) ∧
    (∫ p, (C.chi 3 p : ℂ) * (√h : ℂ) * W.radialRay w ψ r s h p T) =
      W.directBand C w ψ r s h T + W.testedFront C w ψ r s h T := by
  let A := fun (j : ℤ) (p : ℝ) => (C.chi 3 p:ℂ) * (√h : ℂ) *
    W.planar (imageDistance r s (ψ + 2*j*w)) h p T
  let B := fun p => (C.chi 3 p:ℂ) * (√h : ℂ) *
    (W.test h p T).action (diffractiveWave w ψ r s)
  have he : (fun p => (C.chi 3 p:ℂ) * (√h : ℂ) * W.radialRay w ψ r s h p T) =
      fun p => (∑ j ∈ illuminated w ψ, A j p) + B p := by
    ext p : 1
    simp only [radialRay,mul_add,Finset.mul_sum,B,Radial.action_diffractive _ hr hs hw]
    rfl
  have hi (j) (_ : j ∈ illuminated w ψ) : Integrable (A j) :=
    W.freq_planar hc (show 0 ≤ imageDistance r s (ψ + 2*j*w) from sqrt_nonneg _) h T
  have hb : Integrable B := (W.testedFront_eq hc hw hr hs ψ h T).1
  rw [he,integral_add (integrable_finsetSum _ hi) hb,integral_finsetSum _ hi]
  exact ⟨(integrable_finsetSum _ hi).add hb,rfl⟩

end Slab


end Polygon.Transfer.NormalForm.Cone
