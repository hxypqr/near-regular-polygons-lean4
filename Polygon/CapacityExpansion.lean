import Polygon.CapacityAngular
import Polygon.CapacityBessel

/-! Individual normalized modes. The scaled eigenvalue τ is λ times
the square of the fixed sector radius. The variables are normalized
radius x and normalized angle t = νθ. -/
noncomputable section
namespace Polygon.Capacity

structure Expansion where
  ν : ℝ
  τ : ℝ
  low : 1 ≤ ν
  high : ν ≤ 4
  nonneg : 0 ≤ τ
  small : τ ≤ 1
  coeff : ℕ → ℝ

namespace Expansion
open Real Bessel

variable (S : Expansion)
def z (x : ℝ) := S.τ*x^2
def power (n : ℕ) := ((n:ℝ)+1)*S.ν
def order (n : ℕ) := ((n:ℝ)+2)*S.ν
def mode (n : ℕ) (x t : ℝ) := S.coeff (n+2) * x^(S.power n) *
  F (S.order n) (S.z x) * angularRatio (n+2) t

def radial (n : ℕ) (x t : ℝ) := S.coeff (n+2) * x^(S.power n - 1) *
  (S.power n * F (S.order n) (S.z x) + 2*S.z x*dF (S.order n) (S.z x)) *
  angularRatio (n+2) t

def angularPart (n : ℕ) (x t : ℝ) := S.coeff (n+2) * x^(S.power n - 1) *
  S.ν * F (S.order n) (S.z x) * deriv (angularRatio (n+2)) t

def G (x t : ℝ) := S.coeff 1 * F S.ν (S.z x) + ∑' n, S.mode n x t

def radialPart (x t : ℝ) := S.coeff 1 * (dF S.ν (S.z x) * (S.τ*(2*x))) +
  ∑' n, S.radial n x t

def transverse (x t : ℝ) := ∑' n, S.angularPart n x t

lemma order_ge (n : ℕ) : 1 ≤ S.order n := by
  unfold order
  nlinarith [S.low,Nat.cast_nonneg (α:=ℝ) n]

lemma z_nonneg (x : ℝ) : 0 ≤ S.z x := mul_nonneg S.nonneg (sq_nonneg _)

lemma z_le {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) : S.z x ≤ x := by
  exact (mul_le_of_le_one_left (sq_nonneg _) S.small).trans (by nlinarith)

lemma z_small {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) : S.z x ≤ 1 :=
  (S.z_le hx hx').trans (by linarith)

lemma dz (x : ℝ) : HasDerivAt S.z (S.τ*(2*x)) x := by
  unfold z
  simpa using! (hasDerivAt_pow 2 x).const_mul S.τ

lemma d_radial (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (t : ℝ) :
    HasDerivAt (fun r => S.mode n r t) (S.radial n x t) x := by
  have hf := (derivative (S.order_ge n) (S.z_nonneg x) (S.z_small hx hx')).1.comp x (S.dz x)
  have hp := (hasDerivAt_id' x).rpow_const (p := S.power n) (Or.inl hx.ne')
  have hh := (((hp.const_mul (S.coeff (n+2))).mul hf).mul_const (angularRatio (n+2) t))
  convert! hh using 1
  unfold radial
  simp only [Function.comp_apply,one_mul]
  have he : x^(S.power n) = x^(S.power n - 1) * x := by
    rw [← Real.rpow_add_one hx.ne',sub_add_cancel]
  rw [he]
  unfold z
  ring

lemma d_angular (n : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (S.mode n x) (x/S.ν*S.angularPart n x t) t := by
  obtain ⟨d,hd,_⟩ := angular_derivative (n+2) t
  have hh := hd.const_mul (S.coeff (n+2) * x^(S.power n) * F (S.order n) (S.z x))
  convert! hh using 1
  unfold angularPart
  rw [hd.deriv]
  have he : x^(S.power n) = x^(S.power n - 1) * x := by
    rw [← Real.rpow_add_one hx.ne',sub_add_cancel]
  rw [he]
  have hν : 0 < S.ν := lt_of_lt_of_le zero_lt_one S.low
  field_simp

end Expansion
end Polygon.Capacity
