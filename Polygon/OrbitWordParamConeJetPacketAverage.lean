import Polygon.OrbitWordParamConeJetPacketShift

/-! # Radial packet integrals as averages of compact packet integrals -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


def radialTest (v ξ : Plane) (t κ : ℝ) (a : Plane → ℂ) (u : Plane) :=
  Hexagon.Packet.phase ((inner ℝ ξ (t • u)+κ*‖v+t • u‖)/t^2)*a u

lemma radialTest_int (ha : Integrable a) (v ξ : Plane) (t κ : ℝ) :
    Integrable (radialTest v ξ t κ a) := by
  let F := fun u => Hexagon.Packet.phase ((inner ℝ ξ (t • u)+κ*‖v+t • u‖)/t^2)
  have hf : Continuous F := by unfold F Hexagon.Packet.phase; fun_prop
  refine ha.norm.mono' (hf.aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
  filter_upwards with u
  simp only [radialTest,norm_mul,norm_phase,one_mul,le_refl]

lemma radial_disk (v ξ : Plane) (t κ : ℝ) (a : Plane → ℂ) (y : Plane) :
    (∫ u, diskPiece (radialTest v ξ t κ a) y u) =
      Hexagon.Packet.phase (inner ℝ ξ (t • y)/t^2) *
      radialIntegral (v+t • y) ξ t κ (diskPiece a y) := by
  rw [radialIntegral,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [diskPiece,radialTest,smul_add,inner_add_right,← add_assoc v,
    add_assoc (inner ℝ ξ (t • y)),add_div,phase_add,diskPiece]
  simp only [mul_assoc]

theorem radial_average (ha : Integrable a) (v ξ : Plane) (t κ : ℝ) :
    radialIntegral v ξ t κ a =
    ∫ y, Hexagon.Packet.phase (inner ℝ ξ (t • y)/t^2) *
      radialIntegral (v+t • y) ξ t κ (diskPiece a y) := by
  simp_rw [←radial_disk]
  exact (diskPiece_sum (radialTest_int ha v ξ t κ)).symm

theorem radial_disk_bound {B : ℝ} 
    (he : ∀ u ∈ disk, ‖a (y+u)‖ ≤ B) (v ξ : Plane) (t κ : ℝ) :
    ‖radialIntegral v ξ t κ (diskPiece a y)‖ ≤ B := by
  rw [radialIntegral]
  refine (norm_integral_le_of_norm_le (diskWindow_integrable.norm.const_mul B) ?_).trans_eq ?_
  · filter_upwards with u
    rw [diskPiece,norm_mul,norm_phase,one_mul,norm_mul]
    by_cases hu : diskWindow u = 0
    · simp [hu]
    exact mul_le_mul_of_nonneg_right (he _ (diskWindow_support (subset_tsupport _ hu))) (norm_nonneg _)
  rw [integral_const_mul,diskWindow_norm,mul_one]

end Polygon.Transfer.NormalForm.Sectors.Coherent
