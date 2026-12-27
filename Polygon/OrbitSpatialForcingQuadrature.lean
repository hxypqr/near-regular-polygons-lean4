import Polygon.OrbitSpatialForcingEven
import Polygon.OrbitSpatialForcingFilter

/-! # Dirichlet spectral initialization from a single planar wave
The error is uniform in the angle of the lifted direction to the boundary. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
variable {C : Cutoff} {h : ℝ}

def signalMass (hc : Away C) := ∫ τ, ‖signal hc τ‖

lemma signalMass_nonneg (hc : Away C) : 0 ≤ signalMass hc :=
  integral_nonneg fun _ => norm_nonneg _

lemma filter_gap (hc : Away C) (h : ℝ) (M : Ambient →L[ℂ] Mass K)
    (hu : ∀ t : ℝ, |t| ≤ T → ContinuousAt u t)
    (hb : ∀ t : ℝ, |t| ≤ T →
      ‖M (u t) + M (u (-t)) - doubleCos K t (M (u 0))‖ ≤ ε)
    (he : 0 ≤ ε) :
    ‖M (planarFilter hc h T u) - localCos K hc 0 h T (M (u 0))‖ ≤ signalMass hc * ε := by
  let F := fun τ => signal hc τ • (u (2*π*h*τ) + u (-(2*π*h*τ)))
  have hp : Integrable F (volume.restrict (near h T)) := planar_integrable hc h hu
  have hm : Integrable (M ∘ F) (volume.restrict (near h T)) := M.integrable_comp hp
  have hd : Integrable (density K hc 0 h (M (u 0))) (volume.restrict (near h T)) :=
    (density_integrable K hc 0 h _).integrableOn
  change ‖M (∫ τ in near h T, F τ) - (∫ τ in near h T, density K hc 0 h (M (u 0)) τ)‖ ≤ _
  rw [← M.integral_comp_comm hp]
  change ‖(∫ τ in near h T, (M ∘ F) τ) - _‖ ≤ _
  rw [← integral_sub hm hd]
  refine (norm_integral_le_of_norm_le
    ((signal hc).integrable.norm.integrableOn.mul_const ε) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (near_measurable h T)] with τ hτ
    change |2*π*h*τ| < T at hτ
    simp only [Function.comp_apply,F,Spectral.density,zero_add,map_smul,map_add,← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _ hτ.le) (norm_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right
    (setIntegral_le_integral (signal hc).integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)) he

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
