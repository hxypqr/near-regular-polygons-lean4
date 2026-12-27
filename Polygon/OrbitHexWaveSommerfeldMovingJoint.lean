import Polygon.OrbitHexWaveSommerfeldMovingEquation

/-! The classical free wave and all its jets are jointly continuous in time and space. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


namespace Data
variable (d : Data)

theorem joint : Continuous (Function.uncurry d.field) := by
  rw [continuous_iff_continuousAt]
  intro p
  let G := fun (y : ℝ × Plane) (ζ : Plane) => phase (angular y.1 y.2 ζ) * d.F ζ
  have hi (y : ℝ × Plane) : Integrable (G y) :=
    d.mode_int _ (by unfold angular;fun_prop)
  have hc (ζ : Plane) : Continuous (fun y => G y ζ) :=
    (phase_smooth.continuous.comp
      (show Continuous (fun y : ℝ × Plane => angular y.1 y.2 ζ) by
        unfold angular;fun_prop)).mul continuous_const
  refine tendsto_integral_filter_of_dominated_convergence (F:=G) (f:=G p)
    (fun ζ => ‖d.F ζ‖) (Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
    ?_ (d.cont.integrable_of_hasCompactSupport d.compact).norm ?_
  · exact Eventually.of_forall fun y => Eventually.of_forall fun ζ => by
      simp only [G,norm_mul,norm_phase,one_mul,le_refl]
  exact Eventually.of_forall fun ζ => (hc ζ).continuousAt.tendsto

theorem field_bound (t : ℝ) (x : Plane) : ‖d.field t x‖ ≤ ∫ ζ, ‖d.F ζ‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_phase,one_mul,le_refl]
end Data

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

