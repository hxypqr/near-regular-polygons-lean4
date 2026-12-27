import Polygon.OrbitSectorCaloric
import Polygon.OrbitSectorPacket

/-! # Control of the explicit separated solution up to the sector walls -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

variable {δ ν β t : ℝ} {x : Plane}

lemma pulse_bound (hν : 1 ≤ ν) (hβ : 0 < β) (ht : t ∈ Icc (0:ℝ) 1) (x : Plane) :
    ‖pulse ν β t x‖ ≤ sqrt 2 * (‖x‖^ν * exp (-(β/(1+4*β)*‖x‖^2))) := by
  have hp : 1 ≤ 1+4*β*t := le_add_of_nonneg_right
    (mul_nonneg (by positivity) ht.1)
  have hq : 0 < 1+4*β*t := zero_lt_one.trans_le hp
  have hr : (1/(1+4*β*t))^(ν+1) ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one hq).mpr hp) (by linarith)
  have he : exp (-(β*‖x‖^2)/(1+4*β*t)) ≤ exp (-(β/(1+4*β)*‖x‖^2)) := by
    rw [exp_le_exp,neg_div,neg_le_neg_iff,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) hq
    nlinarith [ht.2]
  rw [pulse,norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (rpow_nonneg (by positivity : 0 ≤ 1/(1+4*β*t)) _),← mul_assoc]
  refine mul_le_mul ?_ he (exp_pos _).le (by positivity)
  apply le_trans (mul_le_of_le_one_right (by positivity) hr)
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)) (by positivity)

lemma harmonic_cont (hν : 1 ≤ ν) :
    Continuous (fun x => sqrt 2 * sin (ν * azimuth x) * ‖x‖^ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hr := (continuous_rpow_const (by linarith : 0 ≤ ν)).comp (continuous_norm (E:=Plane))
  by_cases hx : x = 0
  · subst x
    simp only [ContinuousAt,norm_zero,zero_rpow (by linarith : ν ≠ 0),mul_zero]
    apply squeeze_zero_norm (fun y => show ‖sqrt 2 * sin (ν * azimuth y) * ‖y‖^ν‖ ≤
      sqrt 2 * ‖y‖^ν by
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _),
        Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)) (by positivity))
    simpa [zero_rpow (by linarith : ν ≠ 0)] using (hr.tendsto 0).const_mul (sqrt 2)
  have ha : ContinuousAt azimuth x := by
    unfold azimuth
    have hh : Continuous (fun y : Plane => -(y 1)) := by fun_prop
    exact continuous_arccos.continuousAt.comp (hh.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hx))
  exact (continuousAt_const.mul (continuous_sin.continuousAt.comp (continuousAt_const.mul ha))).mul hr.continuousAt

lemma pulse_envelope (hν : 1 ≤ ν) (hβ : 0 < β) : Envelope (pulse ν β) := by
  constructor
  · intro t ht x
    have ht' := ht.1
    have hp : 0 < 1+4*β*t := by positivity
    have hh : ContinuousAt (fun q : ℝ × Plane => 1+4*β*q.1) (t,x) := by fun_prop
    exact (((harmonic_cont hν).comp continuous_snd).continuousAt.mul
      ((continuous_rpow_const (by linarith : 0 ≤ ν+1)).continuousAt.comp
        (continuousAt_const.div hh hp.ne'))).mul
      (continuous_exp.continuousAt.comp ((show Continuous (fun q : ℝ × Plane => -(β*‖q.2‖^2)) by fun_prop).continuousAt.div
        hh hp.ne'))
  obtain ⟨B,hB⟩ := radial_bound hν (by positivity : 0 < β/(1+4*β))
  exact ⟨sqrt 2 * B,fun t ht x => (pulse_bound hν hβ ht x).trans
    (mul_le_mul_of_nonneg_left (hB _ (norm_nonneg _)) (sqrt_nonneg _))⟩

lemma pulse_decay (hν : 1 ≤ ν) (hβ : 0 < β) (s : ℕ → ℝ) (y : ℕ → Plane)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hy : Tendsto (fun i => ‖y i‖) atTop atTop) :
    Tendsto (fun i => pulse ν β (s i) (y i)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun i => pulse_bound hν hβ (hs i) (y i))
  simpa only [Function.comp_apply,mul_zero] using
    ((radial_decay ν (by positivity : 0 < β/(1+4*β))).comp hy).const_mul (sqrt 2)

end CornerRate.Sector
end Polygon
