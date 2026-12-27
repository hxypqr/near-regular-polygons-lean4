import Polygon.OrbitHexWavePatchPadded
import Polygon.OrbitHexWaveRegionGaussian

/-! Bochner integral of cosine waves on the closed complex mass space. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Weierstrass
open Real Filter Topology MeasureTheory Tail Transfer

def coeff (a t : ℝ) : ℂ := (1/2:ℂ) * weight a t

variable {a : ℝ}

lemma coeff_integrable (ha : 0 < a) : Integrable (coeff a) :=
  (integrable ha).const_mul _

variable (K : Body) (ha : 0 < a)

include ha in
lemma strong_integrable (v : Mass K) :
    Integrable (fun t => coeff a t • doubleCos K t v) := by
  apply ((coeff_integrable ha).norm.mul_const (2*‖v‖)).mono'
    ((coeff_integrable ha).aestronglyMeasurable.smul
    (doubleCos_continuous K v).aestronglyMeasurable)
  exact ae_of_all _ fun t => by
    change ‖coeff a t • doubleCos K t v‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (doubleCos_norm K v t) (norm_nonneg _)

def average (ha : 0 < a) : Operators (Mass K) := by
  let L : Mass K →ₗ[ℂ] Mass K := {
    toFun := fun v => ∫ t, coeff a t • doubleCos K t v
    map_add' := by
      intro v w
      simp only [map_add,smul_add]
      exact integral_add (strong_integrable K ha v) (strong_integrable K ha w)
    map_smul' := by
      intro r v
      change (∫ t, coeff a t • doubleCos K t (r • v)) =
        r • (∫ t, coeff a t • doubleCos K t v)
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with t
      rw [map_smul,smul_comm] }
  refine L.mkContinuous ((∫ t, ‖coeff a t‖) * 2) ?_
  intro v
  rw [mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((coeff_integrable ha).norm.mul_const _)
  exact ae_of_all _ fun t => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (doubleCos_norm K v t) (norm_nonneg _)

lemma average_apply (v : Mass K) :
    average K ha v = ∫ t, coeff a t • doubleCos K t v := rfl

lemma average_basis (i : ℕ) :
    average K ha (basis K i) = (exp (-a*eigen K i):ℂ) • basis K i := by
  rw [average_apply]
  simp only [doubleCos,_root_.add_apply,U_basis,← add_smul,smul_smul,coeff]
  rw [integral_smul_const,spectral K ha]

lemma padded_average (v : Ambient) :
    padded K (average K ha) v = ∫ t, coeff a t • padded K (doubleCos K t) v := by
  let x := (closed K).orthogonalProjectionOnto v
  change (closed K).subtypeL (average K ha x) = _
  rw [average_apply,← (closed K).subtypeL.integral_comp_comm (strong_integrable K ha x)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  rfl

end Polygon.Hexagon.Packet.Spectral.Weierstrass
