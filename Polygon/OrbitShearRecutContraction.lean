import Polygon.Twist

/-! Quantitative descent. Nearest angular lattice reduction followed
by the nearest integral twist cuts squared length by at least half.
This avoids using local finiteness of physical saddle connections. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real
variable {n : ℕ}

lemma nearest_axis (hn : 5 ≤ n) (t : ℝ) :
    ∃ j : ℤ, |t - j*(π/n)| ≤ π/n/2 := by
  have ht : 0 < π/n := by positivity
  let j := ⌊t / (π/n) + 1/2⌋
  have hu : (j:ℝ) - 1/2 ≤ t/(π/n) := by
    linarith [show (j:ℝ) ≤ t/(π/n)+1/2 from Int.floor_le _]
  have hl : t/(π/n) < (j:ℝ)+1/2 := by
    linarith [show t/(π/n)+1/2 < (j:ℝ)+1 from Int.lt_floor_add_one _]
  refine ⟨j,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [(le_div_iff₀ ht).mp hu,(div_lt_iff₀ ht).mp hl]

lemma nearest_twist {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    ∃ k : ℕ, |y - k*x| ≤ x/2 := by
  let k := ⌊y/x + 1/2⌋₊
  have hu : (k:ℝ) - 1/2 ≤ y/x := by
    linarith [show (k:ℝ) ≤ y/x+1/2 from Nat.floor_le (by positivity)]
  have hl : y/x < (k:ℝ)+1/2 := by
    linarith [show y/x+1/2 < (k:ℝ)+1 from Nat.lt_floor_add_one _]
  refine ⟨k,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [(le_div_iff₀ hx).mp hu,(div_lt_iff₀ hx).mp hl]

lemma narrow (hn : 5 ≤ n) {s : ℝ} (hs : 0 < s) (ht : s ≤ π/n/2) :
    2 * sin s ^ 2 ≤ sin (π/n) ^ 2 := by
  have hθ : π/n < π/2 := (Twist.angle_range hn).2
  have hsin := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ s)
    (by linarith [pi_pos] : π/n/2 ≤ π/2) ht
  have hp := sin_pos_of_pos_of_lt_pi hs (by linarith [pi_pos])
  have hc : 0 < cos (π/n) := (Twist.trig_pos hn).2.1
  have he : cos (π/n) = 1 - 2 * sin (π/n/2) ^ 2 := by
    conv_lhs => rw [← mul_div_cancel_left₀ (π/n) two_ne_zero, mul_div_assoc,cos_two_mul']
    linarith [sin_sq_add_cos_sq (π/n/2)]
  nlinarith [sin_sq_add_cos_sq (π/n),cos_le_one (π/n)]

lemma half_length (hn : 5 ≤ n) {s L y : ℝ} (hs : 0 < s) (ht : s ≤ π/n/2)
    (hy : |y| ≤ Twist.c n*(L*sin s)/2) :
    2 * ((L*sin s)^2+y^2) ≤ L^2 := by
  have hz : y^2 ≤ (Twist.c n*(L*sin s)/2)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hp : 0 < sin (π/n) := (Twist.trig_pos hn).1
  have hc : (Twist.c n*(L*sin s)/2)^2 * sin (π/n)^2 =
      (L*sin s)^2 * cos (π/n)^2 := by
    rw [Twist.c,Twist.angle,cot_eq_cos_div_sin]
    field_simp
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  have he := mul_le_mul_of_nonneg_right hz (sq_nonneg (sin (π/n)))
  rw [hc] at he
  have hm := mul_le_mul_of_nonneg_left (narrow hn hs ht) (sq_nonneg L)
  nlinarith only [he,hm,congrArg (fun q => (L*sin s)^2*q) (sin_sq_add_cos_sq (π/n))]

end Polygon.Transfer.Shear.Axis

