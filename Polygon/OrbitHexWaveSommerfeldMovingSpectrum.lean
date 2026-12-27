import Polygon.OrbitHexWaveSommerfeldMovingCarrier

/-! Exact Fourier formula for the rescaled carrier. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


lemma translate_dilate (F : Plane → ℂ) (x : Plane) {d : ℝ} (hd : 0 < d) :
    (∫ z, F z) = (d : ℂ)^2 * ∫ u, F (x + d • u) := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun u => F (x+u)) d
    (hR:=hd.le),integral_add_left_eq_self]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_pow,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hd.ne')),one_mul]

lemma phase_translate (x u ξ ζ : Plane) (h : ℝ) :
    -2*π*⟪x+√h • u,ζ⟫_ℝ + 2*π*⟪x+√h • u,carrier h ξ⟫_ℝ =
    -2*π*⟪x,ζ-carrier h ξ⟫_ℝ + -2*π*⟪u,relative h ξ ζ⟫_ℝ := by
  simp only [relative,inner_sub_right,inner_add_left,
    real_inner_smul_right,real_inner_smul_left]
  ring

def spectrum (g : Plane → ℂ) (h : ℝ) (x ξ ζ : Plane) : ℂ :=
  ↑(√h) * phase (-2*π*⟪x,ζ-carrier h ξ⟫_ℝ) * g (relative h ξ ζ)

theorem fourier_state (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ ζ : Plane) :
    𝓕 (state g h x ξ) ζ = spectrum (𝓕 g : 𝓢(Plane, ℂ)) h x ξ ζ := by
  rw [Real.fourier_eq',translate_dilate _ x (Real.sqrt_pos.mpr hh),
    spectrum,SchwartzMap.fourier_coe,Real.fourier_eq',←integral_const_mul,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [state,smul_eq_mul,add_sub_cancel_left,inv_smul_smul₀
    (Real.sqrt_pos.mpr hh).ne',show ∀ a : ℝ, Complex.exp (↑a * Complex.I) = phase a from fun a => rfl]
  rw [←mul_assoc (phase _) (phase _ * _),←mul_assoc (phase _) (phase _),←phase_add,
    phase_translate,phase_add]
  push_cast
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  field_simp

theorem fourier_packet (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ : Plane) :
    (fun ζ => (𝓕 (packet g hh x ξ)) ζ) =ᵐ[volume] spectrum (𝓕 g : 𝓢(Plane, ℂ)) h x ξ := by
  have he := packet_ae g hh x ξ
  filter_upwards [pointwise _ ((state_integrable g hh x ξ).congr he.symm)] with ζ hz
  exact hz.trans ((Real.fourier_congr_ae he ζ).trans (fourier_state g hh x ξ ζ))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

