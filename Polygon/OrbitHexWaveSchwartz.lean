import Polygon.OrbitHexWaveStationary

/-! Uniform stationary phase for a compact family in Schwartz space.
No Fourier-side assumptions or bounds on the oscillatory integrals are
imposed on the amplitudes. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real Filter Topology MeasureTheory Finset

open FourierTransform
open scoped SchwartzMap FourierTransform InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 7)

def rescale : E ≃L[ℝ] E where
  toFun := fun x => (2*π) • x
  invFun := fun x => (2*π)⁻¹ • x
  map_add' := by intros;rw [smul_add]
  map_smul' := by intros;exact smul_comm _ _ _
  left_inv := by intro x;exact inv_smul_smul₀ (by positivity) _
  right_inv := by intro x;exact smul_inv_smul₀ (by positivity) _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def fourierNormal (a : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ rescale a)

def pull (a : 𝓢(E, ℂ)) (x : V) : ℂ := a (WithLp.toLp 2 x)

lemma continuous_fourierNormal : Continuous fourierNormal :=
  continuous_fourier.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ rescale).continuous


lemma Q_abs (x : V) : |Q x| ≤ ‖(WithLp.toLp 2 x : E)‖^2 := by
  rw [Q,EuclideanSpace.norm_sq_eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  change |sign i * x i ^ 2 / 2| ≤ ‖x i‖^2
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (x i)),Real.norm_eq_abs,sq_abs]
  rcases sign_cases i with hi|hi <;> rw [hi] <;> norm_num <;> nlinarith

lemma moment_integrable (a : 𝓢(E, ℂ)) :
    Integrable (fun ξ => |Q ξ| * ‖pull a ξ‖) := by
  have hi := (PiLp.volume_preserving_toLp (Fin 7)).integrable_comp_of_integrable
    (a.integrable_pow_mul volume 2)
  refine hi.mono' ?_ ?_
  · exact ((show Continuous (fun ξ => |Q ξ|) by unfold Q;fun_prop).aestronglyMeasurable.mul
      ((PiLp.volume_preserving_toLp (Fin 7)).integrable_comp_of_integrable a.integrable).norm.aestronglyMeasurable)
  · filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Q_abs _) (norm_nonneg _)

lemma symbol_schwartz (a : 𝓢(E, ℂ)) : Symbol (pull a) (pull (fourierNormal a)) := by
  have hp := PiLp.volume_preserving_toLp (Fin 7)
  refine ⟨hp.integrable_comp_of_integrable a.integrable,
    hp.integrable_comp_of_integrable (fourierNormal a).integrable,?_,moment_integrable _⟩
  intro x
  let b := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ rescale a
  let y : E := (2*π)⁻¹ • (WithLp.toLp 2 x : E)
  have he : b y = pull a x := by
    change a ((2*π) • ((2*π)⁻¹ • (WithLp.toLp 2 x : E))) = _
    rw [smul_inv_smul₀ (by positivity)]
    rfl
  have hf : (𝓕⁻ (fourierNormal a)) y = b y := by
    change (𝓕⁻ (𝓕 b)) y = _
    rw [fourierInv_fourier_eq]
  rw [← he,← hf,SchwartzMap.fourierInv_coe,Real.fourierInv_eq',
    ← hp.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with ξ
  have hi : 2*π*⟪(WithLp.toLp 2 ξ:E),y⟫_ℝ = pairing ξ x := by
    rw [show y = (2*π)⁻¹ • (WithLp.toLp 2 x:E) by rfl,real_inner_smul_right,
      mul_inv_cancel_left₀ (by positivity),PiLp.inner_apply,pairing]
    apply sum_congr rfl
    intro i _
    rw [RCLike.inner_apply]
    simp [mul_comm]
  rw [hi]
  rfl

def major (a : 𝓢(E, ℂ)) : ℝ :=
  let p := (volume : Measure E).integrablePower
  2 ^ p * (∫ x : E, (1 + ‖x‖) ^ (-(p:ℝ))) *
    (SchwartzMap.seminorm ℝ 0 0 a + SchwartzMap.seminorm ℝ (2+p) 0 a)

theorem major_continuous : Continuous major := by
  exact continuous_const.mul
    (((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (0,0)).add
      ((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm
        (2 + (volume : Measure E).integrablePower,0)))

theorem weight_le (a : 𝓢(E, ℂ)) : weight (pull a) ≤ major a := by
  have hi := a.integrable_pow_mul volume 2
  have hp := PiLp.volume_preserving_toLp (Fin 7)
  refine (integral_mono_ae (moment_integrable a) (hp.integrable_comp_of_integrable hi) ?_).trans ?_
  · filter_upwards with ξ
    exact mul_le_mul_of_nonneg_right (Q_abs ξ) (norm_nonneg _)
  · simp only [Function.comp_apply]
    rw [hp.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun x : E => ‖x‖^2 * ‖a x‖)]
    simpa only [norm_iteratedFDeriv_zero,major] using
      a.integral_pow_mul_iteratedFDeriv_le ℝ volume 2 0

end Polygon.Hexagon.Packet.Quadratic
