import Polygon.BridgeCorner

/-! # Normalized wedge kernel

For opening π/ν and distance x from the vertex in units of √t, the
two normal derivatives of the separated wedge kernel give the series
below. This file estimates that series. The kernel identity itself is a
separate hypothesis. -/
noncomputable section
namespace Polygon.Wedge
open Real Filter Set Topology

def coefficient (ν x : ℝ) (m k : ℕ) :=
  (m:ℝ)^2 * (x^2/4)^((m:ℝ)*ν) * ((x^2/4)^2)^k /
    ((k.factorial:ℝ)*Gamma ((m:ℝ)*ν+k+1))

def profile (ν x : ℝ) :=
  (4*ν^3*exp (-(x^2/2))/x^2) * ∑' m, ∑' k, coefficient ν x m k

def weight (m : ℕ) := (m:ℝ)^2 * ((1:ℝ)/4)^m
def ratio (k : ℕ) := ((1:ℝ)/4)^k

lemma weight_sum : Summable weight :=
  summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1:ℝ)/4‖ < 1)

lemma ratio_sum : Summable ratio := summable_geometric_of_lt_one (by norm_num) (by norm_num)

variable {ν x : ℝ}

lemma part (hν : 1 < ν) (hx : 0 < x) (hx' : x ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    (x^2/4)^((m:ℝ)*ν) ≤ 4 * (x^2)^ν * ((1:ℝ)/4)^m := by
  have h : 0 < x^2/4 := by positivity
  have hc : x^2/4 ≤ 1/4 := by nlinarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (x^2/4)^ν ≤ (x^2)^ν :=
    rpow_le_rpow h.le (by linarith) (by linarith)
  have he := rpow_le_rpow_of_exponent_ge h (by linarith) (show
    (m:ℝ)-1 ≤ (m:ℝ)*ν-ν by nlinarith)
  have he' := he.trans (rpow_le_rpow h.le hc (by linarith))
  rw [rpow_sub h,rpow_sub (by norm_num : (0:ℝ)<1/4),rpow_one,rpow_natCast,
    div_le_iff₀ (by positivity)] at he'
  refine he'.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_)
  ring

lemma bounds (hν : 1 < ν) (hx : 0 < x) (hx' : x ≤ 1) (m k : ℕ) :
    0 ≤ coefficient ν x m k ∧ coefficient ν x m k ≤
      4 * (x^2)^ν * weight m * ratio k := by
  by_cases hm : m = 0
  · subst m
    simp [coefficient,weight]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hg : 1 ≤ Gamma ((m:ℝ)*ν+k+1) := by
    have h : 2 ≤ (m:ℝ)*ν+k+1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact Gamma_two.symm.trans_le (Gamma_strictMonoOn_Ici.monotoneOn
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h)
  have hk : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hd := one_le_mul_of_one_le_of_one_le hk hg
  have ht : ((x^2/4)^2)^k ≤ ((1:ℝ)/4)^k := by
    have hu : x^2/4 ≤ 1/4 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg x]) _
  unfold coefficient
  refine ⟨div_nonneg (by positivity) (zero_le_one.trans hd),?_⟩
  refine (div_le_self (by positivity) hd).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (part hν hx hx' (m := m) (by omega))
    (sq_nonneg _)) ht (by positivity) (by positivity)).trans_eq ?_
  unfold weight ratio
  ring

def constant (ν : ℝ) :=
  16*ν^3*(∑' m, weight m)*(∑' k, ratio k)

lemma constant_pos (hν : 1 < ν) : 0 < constant ν := by
  have hw := weight_sum.tsum_pos (fun i => by unfold weight; positivity) 1 (by norm_num [weight])
  have hr := ratio_sum.tsum_pos (fun i => by unfold ratio; positivity) 0 (by norm_num [ratio])
  have : 0 < ν := by linarith
  unfold constant
  positivity

lemma total (hν : 1 < ν) (hx : 0 < x) (hx' : x ≤ 1) :
    ∑' m, ∑' k, coefficient ν x m k ≤
      4 * (x^2)^ν * (∑' m, weight m) * (∑' k, ratio k) := by
  have hr (m : ℕ) := ratio_sum.mul_left (4*(x^2)^ν * weight m)
  have hs (m : ℕ) := Summable.of_nonneg_of_le
    (fun k => (bounds hν hx hx' m k).1) (fun k => (bounds hν hx hx' m k).2) (hr m)
  have hu (m : ℕ) : ∑' k, coefficient ν x m k ≤ 4*(x^2)^ν * weight m * ∑' k, ratio k := by
    rw [← tsum_mul_left]
    exact (hs m).tsum_le_tsum (fun k => (bounds hν hx hx' m k).2) (hr m)
  have h := (weight_sum.mul_left (4*(x^2)^ν)).mul_right (∑' k, ratio k)
  have hh := Summable.of_nonneg_of_le
    (fun m => tsum_nonneg (fun k => (bounds hν hx hx' m k).1)) hu h
  have hle := hh.tsum_le_tsum hu h
  rwa [tsum_mul_right,tsum_mul_left] at hle

theorem estimate (hν : 1 < ν) (hx : 0 < x) (hx' : x ≤ 1) :
    profile ν x ≤ constant ν * x^(2*(ν-1)) := by
  have hpos : 0 < ν := by linarith
  have hh : 0 ≤ ∑' m, ∑' k, coefficient ν x m k :=
    tsum_nonneg fun m => tsum_nonneg fun k => (bounds hν hx hx' m k).1
  have he := exp_le_one_iff.mpr (show -(x^2/2) ≤ 0 by nlinarith)
  unfold profile
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
    (total hν hx hx') hh (by positivity)).trans_eq ?_
  rw [show 2*(ν-1) = ((2:ℕ):ℝ)*(ν-1) by norm_num,Real.rpow_natCast_mul hx.le,
    rpow_sub (by positivity),rpow_one,constant]
  ring

end Polygon.Wedge
