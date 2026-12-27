import Polygon.OrbitHexWaveSommerfeldMovingWeight

/-! Spatial truncation of the propagated packet, with a window of any fixed multiple of the angular scale. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


open Tail

def density (h : ℝ) (x z : Plane) := ((√h)⁻¹)^2 * weight ((√h)⁻¹ • (z-x))

lemma density_integrable (hh : 0 < h) (x : Plane) : Integrable (density h x) :=
  (((integrable_comp_smul_iff volume weight
    (inv_ne_zero (Real.sqrt_pos.mpr hh).ne')).mpr weight_int).comp_sub_right x).const_mul _

lemma density_mass (hh : 0 < h) (x : Plane) :
    (∫ z, density h x z) = ∫ z, weight z := by
  unfold density
  rw [integral_const_mul,integral_sub_right_eq_self
    (fun z => weight ((√h)⁻¹ • z)) x,
    Measure.integral_comp_smul_of_nonneg volume weight _ (hR:=by positivity)]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,←mul_assoc,
    mul_inv_cancel₀ (by positivity : (√h)⁻¹^2 ≠ 0),one_mul]

lemma away_state {g : 𝓢(Plane, ℂ)} {M ρ : ℝ} (hh : 0 < h)
    (x ξ : Plane) (F : FilterMask)
    (hF : ∀ z, dist z x < ρ → F.f z = 1)
    (hg : ∀ η : Plane, ρ ≤ √h*‖η‖ → ‖g η‖ ≤ M*weight η) :
    ‖packet g hh x ξ - F.clip (packet g hh x ξ)‖^2 ≤ (2*M)^2 * ∫ z, weight z := by
  let v := packet g hh x ξ
  rw [ambient_norm,←density_mass hh x,←integral_const_mul]
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm
    (Lp.memLp (v-F.clip v)).1).mp (Lp.memLp (v-F.clip v)))
    ((density_integrable hh x).const_mul _)
  filter_upwards [Lp.coeFn_sub v (F.clip v),F.clip_ae v,F.bounded,
    packet_ae g hh x ξ] with z he hf hb hv
  change v z = _ at hv
  rw [he,Pi.sub_apply,hf,←one_sub_mul,hv]
  rcases lt_or_ge (dist z x) ρ with hz|hz
  · rw [hF _ hz,sub_self,zero_mul,norm_zero,zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (weight_nonneg _))
  let η := (√h)⁻¹ • (z-x)
  have ht : ρ ≤ √h*‖η‖ := by
    rw [← Real.norm_of_nonneg (Real.sqrt_nonneg h),← norm_smul,
      show η = (√h)⁻¹ • (z-x) from rfl,smul_inv_smul₀ (Real.sqrt_pos.mpr hh).ne',←dist_eq_norm]
    exact hz
  have hl : ‖1-F.f z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hu := weight_nonneg η
  simp only [state,norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ (√h)⁻¹ by positivity)]
  calc
    _ ≤ (2 * ((√h)⁻¹ * (M * weight η)))^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul hl
        (mul_le_mul_of_nonneg_left (hg _ ht) (by positivity)) (by positivity) (by norm_num)) _
    _ = (2*M)^2 * (((√h)⁻¹)^2 * (weight η)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show (weight η)^2 ≤ weight η by nlinarith [weight_le_one η]) (sq_nonneg _)) (sq_nonneg _)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

