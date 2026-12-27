import Polygon.OrbitHexWaveSommerfeldTime

/-! # An integrable angular majorant uniform up to a geometrical front -/

noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet
variable {a u k r s ω : ℝ}

lemma cosh_lower {x : ℝ} (hx : 0 ≤ x) :
    x^2 ≤ 8*(cosh x - 1) := by
  have he : x/4 ≤ sinh (x/2) := by
    rw [sinh_eq]
    linarith [add_one_le_exp (x/2),exp_le_one_iff.mpr (by linarith : -(x/2) ≤ 0)]
  have h := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  nlinarith [cosh_sq_sub_sinh_sq (x/2),pow_le_pow_left₀ (by positivity : 0 ≤ x/4) he 2]

def cauchy (b y : ℝ) := 4/b * (1+(b⁻¹*y)^2)⁻¹

lemma cauchy_mass {b : ℝ} (hb : 0 < b) :
    (∫ y, cauchy b y) = 4*π := by
  have he := Measure.integral_comp_mul_left (fun y : ℝ => (1+y^2)⁻¹) b⁻¹
  rw [inv_inv,abs_of_pos hb,smul_eq_mul,integral_univ_inv_one_add_sq] at he
  unfold cauchy
  rw [integral_const_mul,he]
  field_simp

lemma cauchy_int {b : ℝ} (hb : 0 < b) : Integrable (cauchy b) := by
  by_contra hn
  have h := cauchy_mass hb
  rw [integral_undef hn] at h
  exact (ne_of_lt (by positivity : 0 < 4*π)) h

lemma sine_majorant (hk : 1 ≤ k) (A : ℝ) :
    ∃ f : ℝ → ℝ, IntegrableOn f (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), f y) ≤ 4*π ∧ ∀ y : ℝ, 0 < y → |sine (0+k*y) A| ≤ f y := by
  by_cases ha : sin A = 0
  · exact ⟨fun _ => 0,integrableOn_zero,by simp;positivity,fun y _ => by simp [sine,ha]⟩
  let b := |sin A|
  have hb : 0 < b := abs_pos.mpr ha
  refine ⟨cauchy b,(cauchy_int hb).integrableOn,?_,?_⟩
  · exact (setIntegral_le_integral (cauchy_int hb) (ae_of_all _ fun y => by
      unfold cauchy;positivity)).trans (cauchy_mass hb).le
  intro y hy
  have hky : y ≤ k*y := le_mul_of_one_le_left hy.le hk
  have hkd : 0 < k*y := hy.trans_le hky
  have he : cauchy b y = 4*b / (b^2+y^2) := by unfold cauchy;field_simp
  have h₀ : b^2 ≤ 2*(1-cos A) := by
    unfold b
    rw [sq_abs]
    nlinarith [sin_sq_add_cos_sq A,sq_nonneg (cos A-1)]
  rw [he,sine,zero_add,abs_div,abs_of_pos (mul_pos (by norm_num) (den_pos hkd A))]
  change b / _ ≤ _
  rw [div_le_div_iff₀ (mul_pos (by norm_num) (den_pos hkd A)) (by positivity)]
  rw [mul_comm 4 b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.le
  nlinarith [cosh_lower hkd.le,pow_le_pow_left₀ hy.le hky 2,cos_le_one A]

end Polygon.CornerRate.Angle.Sommerfeld
