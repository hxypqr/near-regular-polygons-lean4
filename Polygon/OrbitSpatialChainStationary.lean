import Polygon.OrbitSpatialChainFresnel

/-! # The transverse stationary phase estimate with a Fourier moment error -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain.Positive
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {m : ℕ}

structure Symbol (a A : V m → ℂ) : Prop where
  physical : Integrable a
  frequency : Integrable A
  synthesis : ∀ x, a x = ∫ ξ, phase (pairing ξ x) * A ξ
  moment : Integrable (fun ξ => |Q ξ| * ‖A ξ‖)

variable {h t : ℝ} {a A : V m → ℂ}

theorem Symbol.damped (S : Symbol a A) (h : ℝ) (ht : 0 < t) :
    (∫ x, kernel h t x * a x) = factor m h t * ∫ ξ, dual h t ξ * A ξ := by
  let F := fun x ξ => kernel h t x * phase (pairing ξ x) * A ξ
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hp : Continuous (fun p : V m × V m => phase (pairing p.2 p.1)) := by
      unfold phase pairing
      fun_prop
    refine ((kernel_integrable (m:=m) h ht).mul_prod S.frequency).norm.mono'
      (((kernel_continuous h t).comp continuous_fst |>.mul hp).aestronglyMeasurable.mul
        S.frequency.aestronglyMeasurable.comp_snd) ?_
    filter_upwards with p
    simp only [Function.uncurry,F,norm_mul,norm_phase,mul_one,le_refl]
  calc
    _ = ∫ x, ∫ ξ, F x ξ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [S.synthesis,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun ξ => (mul_assoc _ _ _).symm))
    _ = ∫ ξ, ∫ x, F x ξ := integral_integral_swap hi
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      unfold F
      rw [integral_mul_const,fourier h ht,mul_assoc]

theorem Symbol.inversion (S : Symbol a A) (hh : 0 < h) :
    (∫ x, phase (Q x / h) * a x) = factor m h 0 * ∫ ξ, phase (-h * Q ξ) * A ξ := by
  have h₁ : Tendsto (fun t => ∫ x, kernel h t x * a x) (𝓝[>] 0)
      (𝓝 (∫ x, phase (Q x / h) * a x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖a x‖)
      (Eventually.of_forall fun t =>
        (kernel_continuous h t).aestronglyMeasurable.mul S.physical.aestronglyMeasurable)
      ?_ S.physical.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (kernel_norm _ ht _)
    · filter_upwards with x
      rw [← kernel_zero hh]
      have hx : ContinuousAt (fun t => kernel h t x) 0 := by
        unfold kernel
        have hr (i : I m) : ContinuousAt (fun t => (radius (sign i) h t)⁻¹) 0 :=
          (show ContinuousAt (radius (sign i) h) 0 by unfold radius;fun_prop).inv₀
            (radius_ne i hh)
        fun_prop
      exact (hx.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  have h₂ : Tendsto (fun t => ∫ ξ, dual h t ξ * A ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, phase (-h * Q ξ) * A ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖A ξ‖)
      (Eventually.of_forall fun t =>
        (dual_continuous h t).aestronglyMeasurable.mul S.frequency.aestronglyMeasurable)
      ?_ S.frequency.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (dual_norm _ ht _)
    · filter_upwards with ξ
      rw [← dual_zero]
      have hx : ContinuousAt (fun t => dual h t ξ) 0 := by unfold dual radius;fun_prop
      exact (hx.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  refine tendsto_nhds_unique h₁ (((factor_continuous (m:=m) hh).tendsto.mono_left
    nhdsWithin_le_nhds |>.mul h₂).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (S.damped h ht).symm

def weight (A : V m → ℂ) := ∫ ξ, |Q ξ| * ‖A ξ‖

theorem Symbol.dual_error (S : Symbol a A) (hh : 0 < h) :
    ‖(∫ ξ, phase (-h * Q ξ) * A ξ) - a 0‖ ≤ h * weight A := by
  have ha : a 0 = ∫ ξ, A ξ := by simp [S.synthesis,pairing,phase]
  have hi : Integrable (fun ξ => phase (-h * Q ξ) * A ξ) := by
    refine S.frequency.norm.mono'
      ((show Continuous (fun ξ => phase (-h * Q ξ)) by unfold phase Q;fun_prop).aestronglyMeasurable.mul
        S.frequency.aestronglyMeasurable) ?_
    filter_upwards with ξ
    simp [norm_phase]
  rw [ha,← integral_sub hi S.frequency,weight,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hi.sub S.frequency).norm (S.moment.const_mul h) ?_)
  filter_upwards with ξ
  change ‖phase (-h * Q ξ) * A ξ - A ξ‖ ≤ _
  rw [← sub_one_mul,norm_mul]
  have he : ‖phase (-h * Q ξ) - 1‖ ≤ h * |Q ξ| := by
    rw [phase,mul_comm _ Complex.I]
    simpa only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hh] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=-h * Q ξ))
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (le_of_eq (by ring))

theorem Symbol.stationary (S : Symbol a A) (hh : 0 < h) :
    ‖(∫ x, phase (Q x / h) * a x) - factor m h 0 * a 0‖ ≤
      √(2*π*h)^m * (h * weight A) := by
  rw [S.inversion hh,← mul_sub,norm_mul,factor_zero hh,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),norm_phase,mul_one]
  exact mul_le_mul_of_nonneg_left (S.dual_error hh) (by positivity)

open FourierTransform
open scoped SchwartzMap FourierTransform InnerProductSpace

abbrev E (m : ℕ) := EuclideanSpace ℝ (I m)

def rescale : E m ≃L[ℝ] E m where
  toFun := fun x => (2*π) • x
  invFun := fun x => (2*π)⁻¹ • x
  map_add' := by intros;rw [smul_add]
  map_smul' := by intros;exact smul_comm _ _ _
  left_inv := by intro x;exact inv_smul_smul₀ (by positivity) _
  right_inv := by intro x;exact smul_inv_smul₀ (by positivity) _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def fourierNormal (a : 𝓢(E m, ℂ)) : 𝓢(E m, ℂ) :=
  𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ rescale a)

def pull (a : 𝓢(E m, ℂ)) (x : V m) : ℂ := a (WithLp.toLp 2 x)

set_option maxHeartbeats 1000000 in
lemma continuous_fourierNormal : Continuous (fourierNormal (m:=m)) :=
  continuous_fourier.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rescale (m:=m))).continuous


lemma Q_abs (x : V m) : |Q x| ≤ ‖(WithLp.toLp 2 x : E m)‖^2 := by
  rw [Q,EuclideanSpace.norm_sq_eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  change |sign i * x i ^ 2 / 2| ≤ ‖x i‖^2
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (x i)),Real.norm_eq_abs,sq_abs]
  rcases sign_cases i with hi|hi <;> rw [hi] <;> norm_num <;> nlinarith

lemma moment_integrable (a : 𝓢(E m, ℂ)) :
    Integrable (fun ξ => |Q ξ| * ‖pull a ξ‖) := by
  have hi := (PiLp.volume_preserving_toLp (I m)).integrable_comp_of_integrable
    (a.integrable_pow_mul volume 2)
  refine hi.mono' ?_ ?_
  · exact ((show Continuous (fun ξ => |Q ξ|) by unfold Q;fun_prop).aestronglyMeasurable.mul
      ((PiLp.volume_preserving_toLp (I m)).integrable_comp_of_integrable a.integrable).norm.aestronglyMeasurable)
  · filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Q_abs _) (norm_nonneg _)

lemma symbol_schwartz (a : 𝓢(E m, ℂ)) : Symbol (pull a) (pull (fourierNormal a)) := by
  have hp := PiLp.volume_preserving_toLp (I m)
  refine ⟨hp.integrable_comp_of_integrable a.integrable,
    hp.integrable_comp_of_integrable (fourierNormal a).integrable,?_,moment_integrable _⟩
  intro x
  let b := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ rescale a
  let y : E m := (2*π)⁻¹ • (WithLp.toLp 2 x : E m)
  have he : b y = pull a x := by
    change a ((2*π) • ((2*π)⁻¹ • (WithLp.toLp 2 x : E m))) = _
    rw [smul_inv_smul₀ (by positivity)]
    rfl
  have hf : (𝓕⁻ (fourierNormal a)) y = b y := by
    change (𝓕⁻ (𝓕 b)) y = _
    rw [fourierInv_fourier_eq]
  rw [← he,← hf,SchwartzMap.fourierInv_coe,Real.fourierInv_eq',
    ← hp.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with ξ
  have hi : 2*π*⟪(WithLp.toLp 2 ξ:E m),y⟫_ℝ = pairing ξ x := by
    rw [show y = (2*π)⁻¹ • (WithLp.toLp 2 x:E m) by rfl,real_inner_smul_right,
      mul_inv_cancel_left₀ (by positivity),PiLp.inner_apply,pairing]
    apply sum_congr rfl
    intro i _
    rw [RCLike.inner_apply]
    simp [mul_comm]
  rw [hi]
  rfl

def major (a : 𝓢(E m, ℂ)) : ℝ :=
  let p := (volume : Measure (E m)).integrablePower
  2 ^ p * (∫ x : E m, (1 + ‖x‖) ^ (-(p:ℝ))) *
    (SchwartzMap.seminorm ℝ 0 0 a + SchwartzMap.seminorm ℝ (2+p) 0 a)

theorem major_continuous : Continuous (major (m:=m)) := by
  exact continuous_const.mul
    (((schwartz_withSeminorms ℝ (E m) ℂ).continuous_seminorm (0,0)).add
      ((schwartz_withSeminorms ℝ (E m) ℂ).continuous_seminorm
        (2 + (volume : Measure (E m)).integrablePower,0)))

theorem weight_le (a : 𝓢(E m, ℂ)) : weight (pull a) ≤ major a := by
  have hi := a.integrable_pow_mul volume 2
  have hp := PiLp.volume_preserving_toLp (I m)
  refine (integral_mono_ae (moment_integrable a) (hp.integrable_comp_of_integrable hi) ?_).trans ?_
  · filter_upwards with ξ
    exact mul_le_mul_of_nonneg_right (Q_abs ξ) (norm_nonneg _)
  · simp only [Function.comp_apply]
    rw [hp.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun x : E m => ‖x‖^2 * ‖a x‖)]
    simpa only [norm_iteratedFDeriv_zero,major] using
      a.integral_pow_mul_iteratedFDeriv_le ℝ volume 2 0

end Polygon.Transfer.NormalForm.Sectors.Chain.Positive

