import Polygon.OrbitHexWaveSommerfeldMovingMoment
import Polygon.OrbitHexWaveSommerfeldMovingWave

/-! Plancherel reduces the cutoff loss to a tail of the fixed Fourier profile. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


lemma loss_identity (hr : 0 < r) (hh : 0 < h) (x ξ : Plane) (T : ℝ)
    (g : 𝓢(Plane, ℂ)) :
    let v := wave T (packet g hh x ξ)
    ‖v-localized hr h ξ v‖^2 =
      ∫ η : Plane, (‖1-mask hr (2*π*√h) η‖ * ‖𝓕 g η‖)^2 := by
  let v := wave T (packet g hh x ξ)
  let w := localized hr h ξ v
  let F := fun η : Plane => (‖1-mask hr (2*π*√h) η‖ * ‖𝓕 g η‖)^2
  have ht : ‖v-w‖^2 = ∫ ζ : Plane, (√h)^2 * F (relative h ξ ζ) := by
    rw [←Lp.norm_fourier_eq (v-w),ambient_norm,show 𝓕 (v-w) = 𝓕 v - 𝓕 w from
      map_sub (fourierCLM ℂ Ambient) v w]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (𝓕 v) (𝓕 w),localized_spec hr h ξ v,
      wave_spec T g hh x ξ] with ζ he hw hv
    change 𝓕 w ζ = _ at hw
    change 𝓕 v ζ = _ at hv
    rw [he,Pi.sub_apply,hw,←one_sub_mul,hv,spectrum]
    simp only [F,norm_mul,norm_phase,one_mul,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg h)]
    ring
  refine ht.trans ?_
  rw [integral_const_mul,show (∫ ζ, F (relative h ξ ζ)) =
    (∫ ζ, F (√h • ζ)) from integral_sub_right_eq_self (fun ζ => F (√h • ζ)) (carrier h ξ),
    Measure.integral_comp_smul_of_nonneg volume F (√h) (hR:=Real.sqrt_nonneg h)]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,←mul_assoc,
    mul_inv_cancel₀ (by positivity : (√h)^2 ≠ 0),one_mul]
  rfl

lemma loss_integrable (hr : 0 < r) (s : ℝ) (g : 𝓢(Plane, ℂ)) :
    Integrable (fun η => (‖1-mask hr s η‖ * ‖g η‖)^2) := by
  apply (((memLp_two_iff_integrable_sq_norm
    (g.memLp 2 volume).1).mp (g.memLp 2 volume)).const_mul (2^2:ℝ)).mono'
  · exact (((continuous_const.sub (mask_smooth hr s).continuous).norm.mul
      g.continuous.norm).pow 2).aestronglyMeasurable
  filter_upwards with η
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (sq_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [mask_norm hr s η]

lemma loss_moment (hr : 0 < r) (hh : 0 < h) (x ξ : Plane) (T : ℝ)
    (g : 𝓢(Plane, ℂ)) (k : ℕ) :
    let v := wave T (packet g hh x ξ)
    ‖v-localized hr h ξ v‖^2 ≤
      (2*(8*(2*π*√h)/r)^k)^2 * ∫ η, moment (𝓕 g) k η := by
  dsimp only
  rw [loss_identity hr hh x ξ T g,←integral_const_mul]
  refine integral_mono (loss_integrable hr _ (𝓕 g))
    ((moment_integrable (𝓕 g) k).const_mul _) fun η => ?_
  rw [moment,←mul_pow,←mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mask_diff hr (by positivity) η k) (norm_nonneg _)) 2

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

