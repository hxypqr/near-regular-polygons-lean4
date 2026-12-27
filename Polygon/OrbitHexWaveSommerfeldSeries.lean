import Polygon.OrbitHexWaveSommerfeld

/-! Abel sums of the sine and cosine angular series. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory
open Complex (I)

def sine (d a : ℝ) := sin a / (2*(cosh d - cos a))
def poissonKernel (d a : ℝ) := sinh d / (2*(cosh d - cos a))

def ratio (d a : ℝ) := Complex.exp (-d + a*I)

lemma ratio_re (d a : ℝ) : (ratio d a).re = exp (-d) * cos a := by simp [ratio,Complex.exp_re]
lemma ratio_im (d a : ℝ) : (ratio d a).im = exp (-d) * sin a := by simp [ratio,Complex.exp_im]

lemma ratio_norm (d a : ℝ) : Complex.normSq (1 - ratio d a) =
    exp (-d) * (2*(cosh d - cos a)) := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,ratio_re,ratio_im,
    Complex.one_re,Complex.one_im,cosh_eq]
  have he : exp (-d) * exp d = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linear_combination exp (-d)^2 * (sin_sq_add_cos_sq a) - he

private lemma geometric_tail (z : ℂ) (h : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n+1)) ((1-z)⁻¹ - 1) := by
  have hz : 1-z ≠ 0 := sub_ne_zero.mpr (fun he => by rw [← he,norm_one] at h;exact lt_irrefl _ h)
  rw [show (1-z)⁻¹ - 1 = (1-z)⁻¹ * z by field_simp;ring]
  exact ((hasSum_geometric_of_norm_lt_one h).mul_right z).congr_fun (fun n => pow_succ z n)

lemma ratio_sum {d : ℝ} (hd : 0 < d) (a : ℝ) :
    HasSum (fun n : ℕ => ratio d a ^ (n+1)) ((1 - ratio d a)⁻¹ - 1) := by
  apply geometric_tail
  rw [ratio,Complex.norm_exp,exp_lt_one_iff]
  simpa using hd

lemma ratio_pow (n : ℕ) (d a : ℝ) :
    ratio d a ^ n = ratio (n*d) (n*a) := by
  rw [ratio,ratio,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  congr 1
  ring

lemma sine_sum {d : ℝ} (hd : 0 < d) (a : ℝ) :
    HasSum (fun n : ℕ => exp (-((n+1:ℝ)*d)) * sin ((n+1:ℝ)*a)) (sine d a) := by
  have hs := Complex.imCLM.hasSum (ratio_sum hd a)
  have he : ((1-ratio d a)⁻¹ - 1).im = sine d a := by
    rw [Complex.sub_im,Complex.inv_im,Complex.sub_im,Complex.one_im,zero_sub,neg_neg,
      sub_zero,ratio_im,ratio_norm,sine]
    exact mul_div_mul_left _ _ (exp_pos _).ne'
  rw [← he]
  apply hs.congr_fun
  intro n
  symm
  change (ratio d a ^ (n+1)).im = _
  rw [ratio_pow,ratio_im,Nat.cast_succ]

lemma cosine_sum {d : ℝ} (hd : 0 < d) (a : ℝ) :
    HasSum (fun n : ℕ => exp (-((n+1:ℝ)*d)) * cos ((n+1:ℝ)*a)) (poissonKernel d a - 1/2) := by
  have hs := Complex.reCLM.hasSum (ratio_sum hd a)
  have he : ((1-ratio d a)⁻¹ - 1).re = poissonKernel d a - 1/2 := by
    rw [Complex.sub_re,Complex.inv_re,Complex.sub_re,Complex.one_re,ratio_re,ratio_norm,poissonKernel]
    have h := (den_pos hd a).ne'
    have h' : exp (-d) * (cosh d + sinh d) = 1 := by
      rw [cosh_add_sinh,← exp_add,neg_add_cancel,exp_zero]
    field_simp
    linarith
  rw [← he]
  apply hs.congr_fun
  intro n
  symm
  change (ratio d a ^ (n+1)).re = _
  rw [ratio_pow,ratio_re,Nat.cast_succ]

end Polygon.CornerRate.Angle.Sommerfeld
