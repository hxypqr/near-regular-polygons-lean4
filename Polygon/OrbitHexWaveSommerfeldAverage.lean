import Polygon.OrbitHexWaveSommerfeldConvolve
import Polygon.OrbitHexWaveSommerfeldFront

/-! Laplace transform of the arcsine average in the physical wave
profile. The identity retains integrability of the unbounded profile. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet.Front

variable {u k : ℝ} {f : ℝ → ℝ}

lemma impulse (hu : 0 < u) :
    (∫ q in Ioi (0:ℝ), pulse u (fun _ => 1) q) = √π / √u := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 1/2) hu
  rw [Gamma_one_half_eq,← sqrt_eq_rpow,sqrt_div zero_le_one,sqrt_one] at h
  refine Eq.trans ?_ (h.trans (by ring))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  dsimp only
  rw [pulse,mul_one,show (1:ℝ)/2-1 = -(1/2) by norm_num,rpow_neg (le_of_lt hq),
    ← sqrt_eq_rpow]
  ring

theorem average_laplace (hu : 0 < u) (hf : IntegrableOn (pulse u f) (Ioi (0:ℝ))) :
    IntegrableOn (fun q => exp (-(u*q)) * average f q) (Ioi (0:ℝ)) ∧
    (∫ q in Ioi (0:ℝ), exp (-(u*q)) * average f q) =
      (∫ q in Ioi (0:ℝ), pulse u f q) * (√π / √u) := by
  have hg : IntegrableOn (pulse u (fun _ => 1)) (Ioi (0:ℝ)) := by
    by_contra hn
    have hp := impulse hu
    rw [integral_undef hn] at hp
    exact (ne_of_lt (by positivity : 0 < √π / √u)) hp
  have hi := hf.integrable_indicator measurableSet_Ioi
  have hj := hg.integrable_indicator measurableSet_Ioi
  have hc : Integrable (fun q => ∫ y, extend (pulse u f) y *
      extend (pulse u (fun _ => 1)) (q-y)) volume :=
    (hi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hj).integral_prod_left
  have he : (∫ q, ∫ y, extend (pulse u f) y * extend (pulse u (fun _ => 1)) (q-y)) =
      (∫ q, extend (pulse u f) q) * (∫ q, extend (pulse u (fun _ => 1)) q) :=
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hi hj
  simp_rw [convolve] at hc he
  unfold extend at hc he
  rw [integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi,impulse hu] at he
  exact ⟨(integrable_indicator_iff measurableSet_Ioi).mp hc,he⟩

lemma front_integrable (hu : 0 < u) (hk : 0 < k) (A B : ℝ) :
    IntegrableOn (frontDensity k u A B) (Ioi (0:ℝ)) := by
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    height_deriv height_inj (frontDensity k u A B)
  rw [height_image] at he
  apply he.mpr
  obtain ⟨C,hC⟩ := angular_bound A B
  have hi : IntegrableOn (fun y => exp (u*(-cosh y)) * angular (0+k*y) A B) (Ioi (0:ℝ)) := by
    refine ((weight_integrable hu).norm.mul_const C).mono'
      (((show Measurable (fun y : ℝ => exp (u*(-cosh y))) by fun_prop).mul
      (angular_meas k 0 A B)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (norm_nonneg _)
  exact (hi.const_mul (4*exp u)).congr ((ae_restrict_mem measurableSet_Ioi).mono
    (fun y hy => (transport k u A B hy).symm))

lemma angular_laplace (hu : 0 < u) (hk : 0 < k) (A B : ℝ) :
    (∫ q in Ioi (0:ℝ), exp (-(u*q)) * average (angularFactor A B k⁻¹) q) =
      4 * exp u * diffraction k u A B 0 * (√π / √u) := by
  rw [(average_laplace (f:=angularFactor A B k⁻¹) hu (front_integrable hu hk A B)).2,
    ← diffraction_front k u A B]
  rfl

end Polygon.CornerRate.Angle.Sommerfeld
