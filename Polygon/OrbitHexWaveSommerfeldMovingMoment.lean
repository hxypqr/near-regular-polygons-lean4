import Polygon.OrbitHexWaveSommerfeldMovingTail

/-! L² moments of Schwartz data and elementary high-frequency tails. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


lemma ambient_norm (v : Ambient) : ‖v‖^2 = ∫ ζ, ‖v ζ‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

def moment (g : 𝓢(Plane, ℂ)) (k : ℕ) (η : Plane) := (‖η‖^k * ‖g η‖)^2

lemma moment_integrable (g : 𝓢(Plane, ℂ)) (k : ℕ) : Integrable (moment g k) := by
  apply ((g.integrable_pow_mul volume (k*2)).mul_const
    (SchwartzMap.seminorm ℂ 0 0 g)).mono'
  · exact (show Continuous (moment g k) by unfold moment; fun_prop).aestronglyMeasurable
  filter_upwards with η
  rw [moment,Real.norm_of_nonneg (sq_nonneg _),mul_pow,←pow_mul,sq ‖g η‖,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ g η) (by positivity)

lemma mask_diff (hr : 0 < r) (hs : 0 < s) (η : Plane) (k : ℕ) :
    ‖1 - mask hr s η‖ ≤ 2*(8*s/r)^k * ‖η‖^k := by
  rcases le_or_gt (s*‖η‖) (r/8) with he|he
  · rw [mask_one hr hs he,sub_self,norm_zero]
    positivity
  have hu : 1 ≤ 8*s/r * ‖η‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  rw [mul_assoc,←mul_pow]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖mask hr s η‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith [mask_norm hr s η]
    _ ≤ _ := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hu)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

