import Polygon.Basic

/-! # Finite part of the sector Laplace transform

The radial parameter is ε = cosh(2t) - 1. The singular area
and side contributions cancel before taking a limit.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real Filter Topology Set

def eps (t : ℝ) := 2*sinh t ^ 2

lemma eps_pos {t : ℝ} (ht : 0 < t) : 0 < eps t := by
  have hs := sinh_pos_iff.mpr ht
  unfold eps
  positivity

lemma eps_identity (t : ℝ) : eps t = cosh (2*t) - 1 := by
  rw [eps,cosh_two_mul]
  linarith [cosh_sq_sub_sinh_sq t]

lemma eps_sq (t : ℝ) : eps t * (eps t + 2) = sinh (2*t)^2 := by
  rw [eps_identity]
  linarith [cosh_sq_sub_sinh_sq (2*t)]

lemma eps_lim : Tendsto eps (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous eps := by unfold eps; fun_prop
  simpa [eps] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

private lemma sinh_lim : Tendsto (fun t : ℝ => sinh t / t) (𝓝[>] 0) (𝓝 1) := by
  simpa [smul_eq_mul,div_eq_inv_mul] using (hasDerivAt_sinh 0).tendsto_slope_zero_right

private def correction (t : ℝ) := (t*cosh t - sinh t) / (t^2 * sinh t)

private lemma correction_lim : Tendsto correction (𝓝[>] 0) (𝓝 (1/3)) := by
  have h : Tendsto (fun t : ℝ => (t*cosh t - sinh t) / t^3) (𝓝[>] 0) (𝓝 (1/3)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t => t*sinh t) (g':=fun t => 3*t^2)
    · filter_upwards with t
      have hh := ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
      rw [show 1 * cosh t + t * sinh t - cosh t = t*sinh t by ring] at hh
      exact hh
    · filter_upwards with t
      have hh := (hasDerivAt_id' t).pow 3
      norm_num at hh
      exact hh
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      positivity
    · simpa using ((show Continuous (fun t : ℝ => t*cosh t - sinh t) by fun_prop).tendsto
        0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    · simpa using ((show Continuous (fun t : ℝ => t^3) by fun_prop).tendsto
        0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    · apply (sinh_lim.div_const 3).congr'
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      field_simp
  have hh := h.div sinh_lim one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hs := sinh_pos_iff.mpr ht
  simp only [correction,Pi.div_apply]
  field_simp

private lemma exp_inv {z : ℝ} (hz : 0 < z) :
    1/(exp (2*z) - 1) = (cosh z / sinh z - 1)/2 := by
  have hs := sinh_pos_iff.mpr hz
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 2*z by positivity))
  field_simp
  rw [two_mul z,exp_add,sinh_eq,cosh_eq,exp_neg]
  field_simp
  ring

def finitePart (q c t : ℝ) :=
  π/(sinh (2*t) * (exp (2*(q*t)) - 1)) - π/q/(2*eps t) +
    (π/2 + arctan (sinh t / cosh t * c))/sinh (2*t)

private lemma atan_lim (c : ℝ) :
    Tendsto (fun t : ℝ => arctan (sinh t / cosh t * c) / t) (𝓝[>] 0) (𝓝 c) := by
  have h := (((hasDerivAt_sinh 0).div (hasDerivAt_cosh 0) (by simp)).mul_const c).arctan
  simpa [smul_eq_mul,div_eq_inv_mul] using h.tendsto_slope_zero_right

set_option maxHeartbeats 600000 in
theorem finitePart_lim {q : ℝ} (hq : 0 < q) (c : ℝ) :
    Tendsto (finitePart q c) (𝓝[>] 0) (𝓝 (π*(q-1/q)/12 + c/2)) := by
  have ht : Tendsto (fun t : ℝ => q*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((show Continuous (fun t : ℝ => q*t) by fun_prop).tendsto
        0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos hq ht
  have hc : Tendsto cosh (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hw := (((((correction_lim.comp ht).const_mul q).sub
      (correction_lim.div_const q)).const_mul (π/4)).add ((atan_lim c).div_const 2)).div
      (sinh_lim.mul hc) (by norm_num)
  convert hw.congr' _ using 2
  · ring
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [finitePart,correction,Function.comp_apply,Pi.div_apply]
  have hs := sinh_pos_iff.mpr ht
  have hs' := sinh_pos_iff.mpr (mul_pos hq ht)
  have hp := cosh_pos t
  rw [show π / (sinh (2*t) * (exp (2 * (q*t)) - 1)) =
    (π / sinh (2*t)) * (1 / (exp (2 * (q*t)) - 1)) by simp only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc],
    exp_inv (mul_pos hq ht),sinh_two_mul,eps]
  field_simp
  ring

end CornerRate.Angle
end Polygon
