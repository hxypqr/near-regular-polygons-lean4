import Polygon.OrbitShearTargets

/-! The physical angle is on a single real branch for every positive
integral pair. The outer exponents parametrize a sequence of distinct
angles in the punctured left neighborhood of zero. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Filter Topology OrbitMark.Closing
variable {n a b : ℕ} {chord : Bool}

lemma x_pos (hn : 5 ≤ n) (hb : 0 < b) (chord : Bool) : 0 < X n chord b := by
  cases chord with
  | false => exact sx_pos hn hb
  | true => exact horizontal_pos hn (by exact_mod_cast hb : (0:ℝ) < b)

lemma before_shear (hn : 5 ≤ n) (hb : 0 < b) (chord : Bool) :
    0 < Y n chord b * sin (π/n) + X n chord b * cos (π/n) := by
  obtain ⟨hs,hc,ht,_⟩ := Twist.trig_pos hn
  have hp := x_pos hn hb chord
  cases chord with
  | false =>
    have hy : 0 < sy n b := by
      unfold sy turns
      rw [cos_two_mul,← add_sub_assoc,add_sub_cancel_left]
      positivity
    exact add_pos (mul_pos hy hs) (mul_pos hp hc)
  | true =>
    have hz : sin (2*(π/n)) * cos (π/n) - cos (2*(π/n)) * sin (π/n) = sin (π/n) := by
      rw [← sin_sub,two_mul,add_sub_cancel_right]
    have hsc := scale_pos hn
    change 0 < vertical n b * sin (π/n) + horizontal n b * cos (π/n)
    rw [vertical,horizontal]
    have he := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hc)
      (add_pos hs (mul_pos (mul_pos (mul_pos hsc (Nat.cast_pos.mpr hb)) ht) hs))
    unfold Twist.angle at he
    convert! he using 1
    linear_combination 2 * cos (π/n) * scale n * (b:ℝ) * sin (2*(π/n)) * hz

lemma after_shear (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (chord : Bool) :
    X n chord b * cos (π/n) < outerY n chord a b * sin (π/n) := by
  have hs : 0 < sin (π/n) := (Twist.trig_pos hn).1
  have hc : 0 < cos (π/n) := (Twist.trig_pos hn).2.1
  have hp := x_pos hn hb chord
  have h : (1:ℝ) ≤ n*a := by exact_mod_cast (show 1 ≤ n*a by exact Nat.mul_pos (by omega) ha)
  have hk : 0 ≤ scale n*a*sin (π/n) - 2*cos (π/n) := by
    rw [scale,cot_eq_cos_div_sin]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hc.le]
  unfold outerY
  linarith only [before_shear hn hb chord,mul_nonneg hk hp.le]

lemma outer_pos (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (chord : Bool) :
    0 < outerY n chord a b := by
  have h := mul_pos (x_pos hn hb chord) (Twist.trig_pos hn).2.1
  exact pos_of_mul_pos_left (h.trans (after_shear hn ha hb chord)) (Twist.trig_pos hn).1.le

def shiftAngle (n : ℕ) (chord : Bool) (a b : ℕ) :=
  -arctan (X n chord b / outerY n chord a b)

theorem shiftAngle_range (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (chord : Bool) :
    shiftAngle n chord a b ∈ Set.Ioo (-(π/n)) 0 := by
  have hx := x_pos hn hb chord
  have hy := outer_pos hn ha hb chord
  have hc : 0 < cos (π/n) := (Twist.trig_pos hn).2.1
  have ht : X n chord b / outerY n chord a b < tan (π/n) := by
    rw [tan_eq_sin_div_cos,div_lt_div_iff₀ hy hc,mul_comm (sin _)]
    exact after_shear hn ha hb chord
  have he := arctan_strictMono ht
  obtain ⟨hl,hu⟩ := Twist.angle_range hn
  unfold Twist.angle at hl hu
  rw [arctan_tan (by linarith) hu] at he
  exact ⟨neg_lt_neg he,neg_neg_of_pos (arctan_pos.mpr (div_pos hx hy))⟩

theorem shiftAngle_lim (hn : 5 ≤ n) (hb : 0 < b) (chord : Bool) :
    Tendsto (fun a => shiftAngle n chord a b) atTop (𝓝[≠] (0:ℝ)) := by
  have hx := x_pos hn hb chord
  have hy : Tendsto (fun a : ℕ => outerY n chord a b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop.const_mul_atTop
      (scale_pos hn)).atTop_mul_const hx)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (Real.continuous_arctan.tendsto 0).comp (hy.const_div_atTop (X n chord b))
    simpa [shiftAngle,Function.comp_def] using h.neg
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (shiftAngle_range hn ha hb chord).2.ne

lemma signed_coords (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b)
    {L : ℝ} (hL : 0 < L) (h : L^2 = X n chord b ^ 2 + outerY n chord a b ^ 2) :
    X n chord b = -L*sin (shiftAngle n chord a b) ∧
    outerY n chord a b = L*cos (shiftAngle n chord a b) := by
  let t := arctan (X n chord b / outerY n chord a b)
  have hy := outer_pos hn ha hb chord
  have hc : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  have ht : tan t = X n chord b / outerY n chord a b := tan_arctan _
  rw [tan_eq_sin_div_cos,div_eq_div_iff hc.ne' hy.ne'] at ht
  have hey : outerY n chord a b = L*cos t := by
    apply (sq_eq_sq₀ hy.le (mul_pos hL hc).le).mp
    rw [mul_pow,h]
    have hh := congrArg (fun z : ℝ => z^2) ht
    rw [mul_pow,mul_pow] at hh
    linear_combination hh - (outerY n chord a b)^2 * sin_sq_add_cos_sq t
  rw [hey] at ht
  change X n chord b = -L*sin (-t) ∧ outerY n chord a b = L*cos (-t)
  rw [sin_neg,cos_neg,neg_mul_neg]
  exact ⟨mul_right_cancel₀ hc.ne' (by linarith),hey⟩

end Polygon.Transfer.Shear
