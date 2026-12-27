import Polygon.OrbitSpatialExactMarginal
import Polygon.OrbitSpatialExactAction

/-! # Stationary phase for the full translated family including all longitudinal samples -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
variable {k : ℕ} {h : ℝ} {a : Variables k → ℂ}

def normalized (a : Variables k → ℂ) (h : ℝ) :=
  ((↑(2*π*h):ℂ)^(k+1))⁻¹ * ∫ v, phase (energy v / h) * a v

theorem reduction (ha : Integrable a) (h : ℝ) :
    normalized a h = oscillation (marginal a) h := by
  let f := fun v : (ℝ × ℝ) × V k =>
    phase (Q v.2 / h) * a ((coordinates k).symm v)
  have hf : Integrable f (volume.prod volume) := by
    have hc : Continuous (fun v : (ℝ × ℝ) × V k => phase (Q v.2 / h)) := by
      unfold phase Q
      fun_prop
    have hi := ((coordinates_preserving k).symm _).integrable_comp_of_integrable ha
    refine hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with v
    simp [f,norm_phase]
  rw [normalized,oscillation]
  congr 1
  calc
    _ = ∫ v, f (coordinates k v) := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [f,energy_coordinates,MeasurableEquiv.symm_apply_apply]
    _ = ∫ v, f v := (coordinates_preserving k).integral_comp' f
    _ = ∫ v, ∫ r, f (r,v) := integral_prod_symm f hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [f,marginal,integral_const_mul]

theorem stationary (ha : Integrable a) {A : V k → ℂ} (S : Symbol (marginal a) A) (hh : 0 < h) :
    ‖normalized a h - stationaryTerm k h (∫ r, a (axis k r))‖ ≤
      amplitude k h * (h * weight A) := by
  rw [reduction ha,← marginal_zero]
  exact S.stationary hh

theorem stationary_jet (ha : Integrable a) {R M : ℝ} (J : Jet R M (marginal a))
    (hh : 0 < h) :
    ‖normalized a h - stationaryTerm k h (∫ r, a (axis k r))‖ ≤
      amplitude k h * (h * jetConstant k R M) := by
  have hs := symbol_schwartz J.symbol
  rw [J.pull_symbol] at hs
  exact (stationary ha hs hh).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((weight_le _).trans J.major_le) hh.le) (amplitude_pos k hh).le)

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
