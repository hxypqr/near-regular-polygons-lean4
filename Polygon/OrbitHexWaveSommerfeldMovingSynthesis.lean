import Polygon.OrbitHexWaveSommerfeldMovingModes

/-! Inverse synthesis of a scaled profile and the exact compact Fourier data for the packet. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


lemma phase_scale (h : ℝ) (x ξ y ζ : Plane) :
    2*π*⟪carrier h ξ + (√h)⁻¹ • ζ,y⟫_ℝ + -2*π*⟪x,(√h)⁻¹ • ζ⟫_ℝ =
    2*π*⟪y,carrier h ξ⟫_ℝ + 2*π*⟪ζ,(√h)⁻¹ • (y-x)⟫_ℝ := by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,inner_sub_right,real_inner_comm y (carrier h ξ),
    real_inner_comm x ζ]
  ring

lemma synthesis (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ y : Plane) :
    (∫ ζ : Plane, phase (2*π*⟪ζ,y⟫_ℝ) * spectrum g h x ξ ζ) =
    state (𝓕⁻ g : 𝓢(Plane, ℂ)) h x ξ y := by
  rw [translate_dilate _ (carrier h ξ) (inv_pos.mpr (Real.sqrt_pos.mpr hh)),
    state,SchwartzMap.fourierInv_coe,Real.fourierInv_eq',
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ζ
  simp only [spectrum,relative,add_sub_cancel_left,smul_inv_smul₀
    (Real.sqrt_pos.mpr hh).ne',smul_eq_mul,
    show ∀ a : ℝ, Complex.exp (↑a * Complex.I) = phase a from fun a => rfl]
  have he := congrArg phase (phase_scale h x ξ y ζ)
  simp only [phase_add] at he
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  rw [Complex.ofReal_inv]
  field_simp at he ⊢
  linear_combination g ζ * he

def seed (hr : 0 < r) (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ : Plane) : Data where
  F ζ := mask hr (2*π*√h) (relative h ξ ζ) * spectrum (𝓕 g : 𝓢(Plane, ℂ)) h x ξ ζ
  cont := by
    have hz : Continuous (relative h ξ) := by unfold relative; fun_prop
    apply ((mask_smooth hr _).continuous.comp hz).mul
    exact (continuous_const.mul (phase_smooth.continuous.comp (by fun_prop))).mul
      ((𝓕 g : 𝓢(Plane, ℂ)).continuous.comp hz)
  compact := by
    refine HasCompactSupport.intro (isCompact_closedBall (carrier h ξ)
      ((r/4)/(2*π*h))) ?_
    intro ζ hζ
    rw [mem_closedBall,dist_eq_norm,not_le,div_lt_iff₀ (by positivity)] at hζ
    rw [mask_zero hr (by positivity),zero_mul]
    rw [relative,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg h),←mul_assoc,
      mul_assoc (2*π),Real.mul_self_sqrt hh.le,mul_comm]
    exact hζ.le

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

