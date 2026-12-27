import Polygon.OrbitHexWaveSommerfeldMovingSpectrum

/-! Combine the moving-center phase with the regularized second-order remainder. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


lemma freq_eq (hh : 0 < h) (ξ ζ : Plane) :
    frequency h ξ (relative h ξ ζ) = (2*π*h) • ζ := by
  rw [frequency,relative,smul_smul,mul_assoc (2*π),Real.mul_self_sqrt hh.le,
    smul_sub,carrier,smul_inv_smul₀ (by positivity)]
  abel

lemma freq_split (hh : 0 < h) {ξ ζ : Plane}
    (he : 2*π*√h * ‖relative h ξ ζ‖ < ‖ξ‖) :
    2*π*h * ‖ζ‖ = ‖ξ‖ +
      2*π*h * ⟪velocity ξ,ζ-carrier h ξ⟫_ℝ +
      (2*π)^2*h * bend ξ (2*π*√h) (relative h ξ ζ) := by
  have hx := radial_split (u:=relative h ξ ζ) (v:=ξ) (t:=2*π*√h)
    (by rw [abs_of_pos (by positivity : 0 < 2*π*√h)]; exact he)
  rw [← show frequency h ξ (relative h ξ ζ) = ξ + (2*π*√h) • relative h ξ ζ from rfl,
    freq_eq hh, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h),mul_pow,Real.sq_sqrt hh.le] at hx
  rw [hx,radialSlope,relative,real_inner_smul_right,
    ←mul_assoc (2*π*√h),mul_assoc (2*π),Real.mul_self_sqrt hh.le]
  rfl

lemma propagating_phase (hh : 0 < h) (x : Plane) {ξ ζ : Plane} (T : ℝ)
    (he : 2*π*√h * ‖relative h ξ ζ‖ < ‖ξ‖) :
    -2*π*T*‖ζ‖ + -2*π*⟪x,ζ-carrier h ξ⟫_ℝ =
      -T*‖ξ‖/h + -2*π*⟪center x ξ T,ζ-carrier h ξ⟫_ℝ +
      (-T*(2*π)^2) * bend ξ (2*π*√h) (relative h ξ ζ) := by
  rw [center,inner_add_left,real_inner_smul_left]
  field_simp
  linear_combination -T * freq_split hh he

lemma moving_multiplier (hr : 0 < r) (hh : 0 < h)
    (hξ : r ≤ ‖ξ‖) (T : ℝ) (x ζ : Plane) (g : Plane → ℂ) :
    mask hr (2*π*√h) (relative h ξ ζ) *
      (phase (-2*π*T*‖ζ‖) * spectrum g h x ξ ζ) =
    phase (-T*‖ξ‖/h) * spectrum
      (fun η => symbol hr ξ (2*π*√h) (-T*(2*π)^2) η * g η)
      h (center x ξ T) ξ ζ := by
  simp only [spectrum,symbol,drift]
  by_cases hz : mask hr (2*π*√h) (relative h ξ ζ) = 0
  · simp only [hz,zero_mul,mul_zero]
  have he : 2*π*√h * ‖relative h ξ ζ‖ < ‖ξ‖ := by
    by_contra! hf
    exact hz (mask_zero hr (by positivity) (by linarith))
  have hp := congrArg phase (propagating_phase hh x T he)
  simp only [phase_add] at hp
  linear_combination (norm:=ring) (↑(√h) * mask hr (2*π*√h) (relative h ξ ζ) *
    g (relative h ξ ζ)) * hp

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

