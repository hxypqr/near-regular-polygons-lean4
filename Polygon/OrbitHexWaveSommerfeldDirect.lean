import Polygon.OrbitHexWaveSommerfeldPhysical

/-! Free geometric rays give the complementary Gaussian term, including
zero-length rays. The normalization is the same as for diffraction. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

def direct (D t : ℝ) := 1/(π*√(t^2-D^2))

variable {D a : ℝ}

lemma square_image (hD : 0 ≤ D) :
    (fun t : ℝ => t^2-D^2) '' Ioi D = Ioi (0:ℝ) := by
  ext q
  constructor
  · rintro ⟨t,(ht : D < t),rfl⟩
    exact sub_pos.mpr (pow_lt_pow_left₀ ht hD (by decide : (2:ℕ) ≠ 0))
  intro hq
  change 0 < q at hq
  have h : D < √(D^2 + q) := (lt_sqrt hD).mpr (lt_add_of_pos_right _ hq)
  exact ⟨_,h,by dsimp only;rw [sq_sqrt (by positivity),add_sub_cancel_left]⟩

theorem direct_heat (ha : 0 < a) (hD : 0 ≤ D) :
    (∫ t in Ioi D, testing a t * direct D t) = exp (-(D^2/(4*a))) / (4*π*a) := by
  have hf (t : ℝ) (_ : t ∈ Ioi D) :
      HasDerivWithinAt (fun t : ℝ => t^2-D^2) (2*t) (Ioi D) t := by
    simpa using (((hasDerivAt_id' t).pow 2).sub_const (D^2)).hasDerivWithinAt
      (s:=Ioi D)
  have hi : InjOn (fun t : ℝ => t^2 - D^2) (Ioi D) := by
    intro x hx y hy h
    exact (sq_eq_sq₀ (hD.trans hx.le) (hD.trans hy.le)).mp (sub_left_injective h)
  let c := exp (-(D^2/(4*a))) / (8*π*a*√(π*a))
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf hi
    (pulse (1/(4*a)) (fun _ => 1))
  rw [square_image hD] at h
  calc
    _ = c * (∫ q in Ioi (0:ℝ), pulse (1/(4*a)) (fun _ => 1) q) := by
      rw [h,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have h₀ : 0 < t := hD.trans_lt ht
      have he : -(t^2/(4*a)) = -(D^2/(4*a)) + -(1/(4*a) * (t^2-D^2)) := by ring
      dsimp only
      rw [testing,direct,he,exp_add,smul_eq_mul,abs_of_pos (by positivity),pulse]
      unfold c
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by
      unfold c
      rw [impulse (by positivity),sqrt_div zero_le_one,sqrt_one,
        sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √4 = 2 by norm_num,sqrt_mul pi_pos.le]
      field_simp
      norm_num

theorem direct_integrable (ha : 0 < a) (hD : 0 ≤ D) :
    IntegrableOn (fun t => testing a t * direct D t) (Ioi D) := by
  by_contra hn
  have h := direct_heat ha hD
  rw [integral_undef hn] at h
  exact (ne_of_lt (by positivity : 0 < exp (-(D^2/(4*a))) / (4*π*a))) h

end Polygon.CornerRate.Angle.Sommerfeld
