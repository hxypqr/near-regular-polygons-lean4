import Polygon.Basic

/-! # An integral substitution for the Poisson representation of Iν

For 0 < r < 1, use the map s ↦ (s-r)/√(1-2rs+r²) of [-1,1].
The additional odd term in the integral vanishes by symmetry.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

def psi (ν s : ℝ) := (1-s^2) ^ (ν-1/2)

def beta (ν : ℝ) := ∫ s in (-1:ℝ)..1, psi ν s

variable {ν r s : ℝ}

lemma psi_cont (hν : 1 ≤ ν) : Continuous (psi ν) :=
  (show Continuous (fun s : ℝ => 1-s^2) by fun_prop).rpow_const fun _ => Or.inr (by linarith)

lemma psi_nonneg (h : s ∈ Icc (-1:ℝ) 1) (ν : ℝ) : 0 ≤ psi ν s :=
  rpow_nonneg (by nlinarith [h.1,h.2] : 0 ≤ 1-s^2) _

lemma beta_pos (hν : 1 ≤ ν) : 0 < beta ν := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((psi_cont hν).intervalIntegrable _ _) _ (by norm_num)
  intro x hx
  exact rpow_pos_of_pos (by nlinarith [hx.1,hx.2] : 0 < 1-x^2) _

private def D (r s : ℝ) := 1-2*r*s+r^2
private def phase (r s : ℝ) := (s-r)/sqrt (D r s)
private def speed (r s : ℝ) := (1-r*s)/sqrt (D r s)^3
private def J (r z : ℝ) := 1-r^2+r^2*z^2
private def extra (r ν z : ℝ) := psi ν z * (r*z/sqrt (J r z))

private lemma D_pos (hr : r ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (-1:ℝ) 1) : 0 < D r s := by
  unfold D
  nlinarith only [sq_pos_of_pos (sub_pos.mpr hr.2),
    mul_nonneg hr.1.le (sub_nonneg.mpr hs.2)]

private lemma J_pos (hr : r ∈ Ioo (0:ℝ) 1) (z : ℝ) : 0 < J r z := by
  unfold J
  nlinarith [hr.1,hr.2,mul_nonneg (sq_nonneg r) (sq_nonneg z)]

private lemma extra_cont (hr : r ∈ Ioo (0:ℝ) 1) (hν : 1 ≤ ν) :
    Continuous (extra r ν) := by
  apply (psi_cont hν).mul
  exact Continuous.div (by fun_prop) (by unfold J; fun_prop)
    (fun z => (sqrt_pos_of_pos (J_pos hr z)).ne')

private lemma phase_deriv (hr : r ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (phase r) (speed r s) s := by
  have hd := D_pos hr hs
  have hq := sqrt_pos_of_pos hd
  have hD : HasDerivAt (D r) (-(2*r)) s := by
    have hh := (((hasDerivAt_id' s).const_mul (2*r)).const_sub 1).add_const (r^2)
    rw [mul_one] at hh
    exact hh
  have hh := ((hasDerivAt_id' s).sub_const r).div (hD.sqrt hd.ne') hq.ne'
  convert! hh using 1
  unfold speed
  field_simp
  rw [sq_sqrt hd.le]
  unfold D
  ring

private lemma phase_point (hr : r ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (-1:ℝ) 1) (ν : ℝ) :
    (psi ν (phase r s) + extra r ν (phase r s)) * speed r s =
      psi ν s * (1-r^2) / (1-2*r*s+r^2)^(ν+1) := by
  have hd := D_pos hr hs
  have hq := sqrt_pos_of_pos hd
  have hn : 0 < 1-r*s := by nlinarith [hr.1,hr.2,hs.2]
  have hj : sqrt (J r (phase r s)) = (1-r*s)/sqrt (D r s) := by
    rw [← sqrt_sq (div_pos hn hq).le]
    congr 1
    rw [J,phase,div_pow,div_pow,sq_sqrt hd.le]
    field_simp
    unfold D
    ring
  have hw : 1 - phase r s^2 = (1-s^2)/D r s := by
    rw [phase,div_pow,sq_sqrt hd.le]
    field_simp
    unfold D
    ring
  have ha : (D r s)^(ν+1) = (D r s)^(ν-1/2) * (sqrt (D r s))^3 := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast hd.le,← rpow_add hd]
    congr 1
    ring
  change _ = _ / (D r s)^(ν+1)
  have hh : 1 + r * phase r s / sqrt (J r (phase r s)) = (1-r^2)/(1-r*s) := by
    rw [hj,phase]
    field_simp
    ring
  rw [extra,← mul_one_add,hh,ha,psi,hw,Real.div_rpow (by nlinarith [hs.1,hs.2]) hd.le]
  have hp := rpow_pos_of_pos hd (ν-1/2)
  unfold speed psi
  generalize 1-r*s = z at hn ⊢
  field_simp

theorem poisson (hr : r ∈ Ioo (0:ℝ) 1) (hν : 1 ≤ ν) :
    (∫ s in (-1:ℝ)..1, psi ν s / (1-2*r*s+r^2)^(ν+1)) = beta ν / (1-r^2) := by
  have hz : (∫ z in (-1:ℝ)..1, extra r ν z) = 0 := by
    have he := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) (extra r ν)
    have ho (z : ℝ) : extra r ν (-z) = -extra r ν z := by
      simp [extra,psi,J,neg_div]
    simp only [ho,intervalIntegral.integral_neg,neg_neg] at he
    linarith
  have hc : ContinuousOn (speed r) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact ContinuousOn.div (by fun_prop) (by unfold D; fun_prop)
      (fun _ hs => pow_ne_zero _ (sqrt_pos_of_pos (D_pos hr hs)).ne')
  have he := intervalIntegral.integral_comp_mul_deriv
    (f:=phase r) (f':=speed r) (g:=fun z => psi ν z + extra r ν z)
    (fun s hs => phase_deriv hr (by simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hs))
    hc ((psi_cont hν).add (extra_cont hr hν))
  have hl : phase r (-1) = -1 := by
    have hp := add_pos zero_lt_one hr.1
    rw [phase,show D r (-1) = (1+r)^2 by unfold D; ring,sqrt_sq hp.le]
    field_simp
    ring
  have hu : phase r 1 = 1 := by
    rw [phase,show D r 1 = (1-r)^2 by unfold D; ring,sqrt_sq (sub_nonneg.mpr hr.2.le),
      div_self (sub_pos.mpr hr.2).ne']
  rw [hl,hu,intervalIntegral.integral_add ((psi_cont hν).intervalIntegrable _ _)
    ((extra_cont hr hν).intervalIntegrable _ _),hz,add_zero] at he
  have hn : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  rw [eq_div_iff hn.ne',← intervalIntegral.integral_mul_const,beta,← he]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num)] at hs
  simp only [Function.comp_apply,phase_point hr hs]
  ring

end CornerRate.Angle
end Polygon
