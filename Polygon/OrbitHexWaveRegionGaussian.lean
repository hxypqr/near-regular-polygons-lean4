import Polygon.OrbitHexWaveCosineStrong

/-! Gaussian averaging of the two temporal frequencies gives the
Dirichlet heat multiplier at the exact geometric time. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Weierstrass
open Real Filter Topology MeasureTheory Tail Transfer

def b (a : ℝ) := 1/(4*a)
def Z (a : ℝ) := √(π / b a)
def weight (a t : ℝ) : ℂ := (Z a : ℂ)⁻¹ * ↑(exp (-b a*t^2))

variable {a : ℝ}

lemma b_pos (ha : 0 < a) : 0 < b a := by unfold b;positivity

lemma integrable (ha : 0 < a) : Integrable (weight a) := by
  exact (integrable_exp_neg_mul_sq (b_pos ha)).ofReal.const_mul _

lemma normalization (ha : 0 < a) :
    (↑π / (b a : ℂ)) ^ (1 / 2 : ℂ) = (Z a : ℂ) := by
  have hb : 0 < (b a : ℂ).re := b_pos ha
  rw [← integral_gaussian_complex hb,Z,← integral_gaussian,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]

lemma weight_phase (ha : 0 < a) (w : ℝ) :
    (∫ t, weight a t * phase (t*w)) = ↑(exp (-a*w^2)) := by
  have hz : (Z a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sqrt_pos_of_pos (div_pos pi_pos (b_pos ha))).ne'
  have hb : (-(b a : ℂ)).re < 0 := by
    rw [Complex.neg_re,neg_lt_zero,Complex.ofReal_re]
    exact b_pos ha
  have he (t : ℝ) : weight a t * phase (t*w) =
      (Z a : ℂ)⁻¹ * Complex.exp (-(b a : ℂ) * t^2 + (w * Complex.I) * t + 0) := by
    rw [weight,phase,mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_cexp_quadratic hb,neg_neg,normalization ha,
    inv_mul_cancel_left₀ hz,Complex.ofReal_exp]
  congr 1
  rw [mul_pow,Complex.I_sq]
  unfold b
  push_cast
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

lemma phase_integrable (ha : 0 < a) (w : ℝ) :
    Integrable (fun t => weight a t * phase (t*w)) := by
  apply (integrable ha).norm.mono' ((integrable ha).aestronglyMeasurable.mul
    (show Continuous (fun t => phase (t*w)) by unfold phase;fun_prop).aestronglyMeasurable)
  exact ae_of_all _ fun t => by rw [Pi.mul_apply,norm_mul,norm_phase,mul_one]

lemma spectral (K : Body) (ha : 0 < a) (i : ℕ) :
    (∫ t, (1/2:ℂ) * weight a t * (frequency K t i + frequency K (-t) i)) =
      ↑(exp (-a * eigen K i)) := by
  have he (t : ℝ) : (1/2:ℂ) * weight a t * (frequency K t i + frequency K (-t) i) =
      (1/2:ℂ) * (weight a t * phase (t*(-speed K i)) + weight a t * phase (t*speed K i)) := by
    rw [frequency,frequency,neg_neg,neg_mul,mul_neg,mul_assoc,mul_add]
  simp_rw [he]
  rw [integral_const_mul,integral_add (phase_integrable ha _) (phase_integrable ha _),
    weight_phase ha,weight_phase ha,neg_sq,speed,sq_sqrt (eigen_nonneg K i)]
  ring

end Polygon.Hexagon.Packet.Spectral.Weierstrass
