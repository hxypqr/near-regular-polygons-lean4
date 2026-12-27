import Polygon.TailPole

/-! Integration by parts reduces a double pole to a simple pole.
The endpoint terms are the same on the two rays. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

variable {v : ℂ} {a t : ℝ}

lemma primitive_dt (hv : OnRay v) (ha : a ≠ 0) (t s : ℝ) :
    HasDerivAt (fun u => phase v a t u / shift v a u)
      (pole v a 2 t s - (t:ℂ)*pole v a 1 t s) s := by
  have hd : HasDerivAt (shift v a) (-v) s := by
    have h := ((hasDerivAt_id' s).ofReal_comp.mul_const v).const_sub (a:ℂ)
    rw [Complex.ofReal_one,one_mul] at h
    exact h
  have hn := shift_ne hv ha s
  have hh := (hd.const_mul (t:ℂ)).cexp.div hd hn
  rw [show pole v a 2 t s - (t:ℂ)*pole v a 1 t s =
      (phase v a t s * (t * (-v)) * shift v a s - phase v a t s * (-v)) /
      shift v a s ^ 2 by rw [pole,pole,pow_one];field_simp;ring]
  exact hh

lemma primitive_limit (hv : OnRay v) (ha : a ≠ 0) (ht : 0 < t) :
    Tendsto (fun u => phase v a t u / shift v a u) atTop (𝓝 0) := by
  have he : Tendsto (fun u : ℝ => exp (t*(a-u)) / (|a|/2)) atTop (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => t*(a-u)) atTop atBot :=
      tendsto_atBot.mpr fun b => by
        filter_upwards [eventually_ge_atTop (a-b/t)] with u hu
        have h1 : a-u ≤ b/t := by linarith
        exact (mul_comm t (a-u)).le.trans ((le_div_iff₀ ht).mp h1)
    have h' := (tendsto_exp_atBot.comp h).div_const (|a|/2)
    rw [zero_div] at h'
    exact h'
  refine squeeze_zero_norm' (Eventually.of_forall fun u => ?_) he
  rw [norm_div,phase_norm hv]
  exact div_le_div_of_nonneg_left (exp_pos _).le (half_pos (abs_pos.mpr ha)) (shift_lower hv a u)

lemma moment_two (hv : OnRay v) (ha : a ≠ 0) (ht : 0 < t) :
    moment v a 2 t - (t:ℂ) * moment v a 1 t = -(Complex.exp (t * (a:ℂ)) / a) := by
  rw [moment,moment,← integral_const_mul,← integral_sub (pole_int hv ha 2 ht)
    ((pole_int hv ha 1 ht).integrable.const_mul _)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => primitive_dt hv ha t s)
    ((pole_int hv ha 2 ht).integrable.sub ((pole_int hv ha 1 ht).integrable.const_mul _))
    (primitive_limit hv ha ht)]
  simp [phase,shift]

theorem jump_two (ha : a ≠ 0) (ht : 0 < t) : jump a 2 t = (t:ℂ) * jump a 1 t := by
  unfold jump
  linear_combination moment_two lo_on ha ht - moment_two hi_on ha ht

end Polygon.Tail
