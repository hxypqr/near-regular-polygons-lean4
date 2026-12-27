import Polygon.OrbitAngleBessel

/-! # Even moments of the Poisson integral for the modified Bessel function -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Angle

def evenMoment (ν : ℝ) (k : ℕ) := ∫ s in (-1:ℝ)..1, s^(2*k) * psi ν s

private def prim (ν : ℝ) (k : ℕ) (s : ℝ) :=
  s^(2*k+1) * (1-s^2)^(ν+1/2)

private def integrand (ν : ℝ) (k : ℕ) (s : ℝ) :=
  (2*k+1:ℝ) * (s^(2*k) * psi ν s) -
  2*(ν+k+1) * (s^(2*(k+1)) * psi ν s)

variable {ν : ℝ}

private lemma primitive_deriv (ν : ℝ) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (prim ν k) (integrand ν k s) s := by
  have hp : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  have ht := (((hasDerivAt_id' s).pow 2).const_sub 1).rpow_const (p:=ν+1/2) (Or.inl hp.ne')
  have hd := ((hasDerivAt_id' s).pow (2*k+1)).mul ht
  convert! hd using 1
  simp only [integrand,psi,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Nat.add_sub_cancel,Pi.pow_apply,show 2*(k+1) = 2*k+2 by omega,pow_add,
    show ν+1/2-1 = ν-1/2 by ring]
  rw [show (1-s^2)^(ν+1/2) = (1-s^2)^(ν-1/2) * (1-s^2) by
    rw [← rpow_add_one hp.ne',show ν-1/2+1 = ν+1/2 by ring]]
  norm_num
  ring

lemma even_rec (hν : 1 ≤ ν) (k : ℕ) :
    2*(ν+k+1) * evenMoment ν (k+1) = (2*k+1:ℝ) * evenMoment ν k := by
  have hc : Continuous (prim ν k) := (continuous_id.pow _).mul
    ((continuous_rpow_const (by linarith : 0 ≤ ν+1/2)).comp (by fun_prop))
  have hm (k : ℕ) : Continuous (fun s => s^(2*k) * psi ν s) :=
    (continuous_id.pow _).mul (psi_cont hν)
  have hi : Continuous (integrand ν k) :=
    (continuous_const.mul (hm k)).sub (continuous_const.mul (hm (k+1)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn (fun _ hs => primitive_deriv ν k hs)
    (hi.intervalIntegrable _ _)
  have hz : prim ν k 1 = 0 ∧ prim ν k (-1) = 0 := by
    norm_num [prim,zero_rpow (by linarith : ν+1/2 ≠ 0)]
  rw [hz.1,hz.2,sub_zero] at he
  unfold integrand at he
  rw [intervalIntegral.integral_sub ((hm k).intervalIntegrable _ _ |>.const_mul _)
    ((hm (k+1)).intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact (sub_eq_zero.mp he).symm

lemma even_formula (hν : 1 ≤ ν) (k : ℕ) :
    evenMoment ν k = beta ν * Gamma (ν+1) * (Nat.factorial (2*k):ℝ) /
      (4^k * (k.factorial:ℝ) * Gamma (ν+k+1)) := by
  induction k with
  | zero =>
    have h := Gamma_pos_of_pos (by linarith : 0 < ν+1)
    simp [evenMoment,beta,h.ne']
  | succ k ih =>
    have hp : 0 < ν+k+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hg := Gamma_pos_of_pos hp
    apply mul_left_cancel₀ (show 2*(ν+k+1) ≠ 0 by positivity)
    rw [even_rec hν,ih,Nat.cast_succ,show ν+((k:ℝ)+1)+1 = ν+k+1+1 by ring,
      Gamma_add_one hp.ne',show 2*(k+1) = 2*k+1+1 by omega,Nat.factorial_succ,
      Nat.factorial_succ,Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
    ring

end CornerRate.Sector
end Polygon
