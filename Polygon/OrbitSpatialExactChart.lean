import Polygon.OrbitSpatialExactScale

/-! # Pullback from an actual phase-space integral

A chart maps the longitudinal and transverse model to the sample variables.
The phase used to define the amplitude is fixed. On the two-dimensional
stationary set it cancels exactly, leaving only the physical integrand
and the Jacobian of the chart. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
variable {k : ℕ} {h : ℝ} {a : Variables k → ℂ}

variable {E : Type} [MeasureSpace E]

structure Chart (k : ℕ) (E : Type) [MeasureSpace E] where
  frame : Variables k ≃ᵐ E
  preserves : MeasurePreserving frame
  g : Variables k → Variables k
  U : Set (Variables k)
  meas : MeasurableSet U
  inj : Set.InjOn g U
  smooth : ∀ v ∈ U, HasFDerivWithinAt g (fderiv ℝ g v) U v

namespace Chart
variable (D : Chart k E) (f : E → ℂ)

def push (v : Variables k) := D.frame (D.g v)

def density := D.U.indicator (fun v => |(fderiv ℝ D.g v).det| • f (D.push v))

def reduced (h : ℝ) (v : Variables k) := (phase (energy v/h))⁻¹ * D.density f v

def Covers := ∀ v, f (D.frame v) ≠ 0 → v ∈ D.g '' D.U

theorem change (hc : D.Covers f) (h : ℝ) :
    (∫ v, f v) = ∫ v, phase (energy v/h) * D.reduced f h v := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Variables k)) := by
    let μ : Measure (Vector k) := volume
    change Measure.IsAddHaarMeasure ((μ.prod μ).prod μ)
    letI : Measure.IsAddHaarMeasure μ := isAddHaarMeasure_volume_pi _
    letI : Measure.IsAddHaarMeasure (μ.prod μ) := Measure.prod.instIsAddHaarMeasure μ μ
    exact Measure.prod.instIsAddHaarMeasure _ _
  rw [← D.preserves.integral_comp' f,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=D.g '' D.U)
      (fun v hv => by exact not_ne_iff.mp fun hh => hv (hc v hh)),
    integral_image_eq_integral_abs_det_fderiv_smul volume D.meas D.smooth D.inj,
    ← integral_indicator D.meas]
  apply integral_congr_ae
  filter_upwards with v
  rw [reduced,mul_inv_cancel_left₀ (show phase (energy v/h) ≠ 0 from Complex.exp_ne_zero _)]
  rfl

theorem axis_reduced (h : ℝ) (r : ℝ × ℝ) :
    D.reduced f h (axis k r) = D.density f (axis k r) := by
  rw [reduced,← energy_coordinates,axis_coordinates]
  simp [Q,phase]

end Chart
end Polygon.Transfer.NormalForm.Sectors.Longitudinal
