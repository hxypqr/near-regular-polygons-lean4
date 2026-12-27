import Polygon.OrbitSquareDomainBase
import Polygon.StrictGreen

/-! Classical eigenvalue equation in the rotated orthonormal coordinates. -/

noncomputable section
namespace Polygon.Square.Domain
open Real Tangential Strict
open scoped ContDiff

def direction (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • (face (π/4)).toContinuousLinearMap + b • (CornerRate.tangent (π/4)).toContinuousLinearMap

lemma direction_apply (a b : ℝ) (p : Plane) :
    direction a b p = a * face (π/4) p + b * CornerRate.tangent (π/4) p := rfl

lemma direction_sq (a b : ℝ) :
    direction a b (axis 0) ^ 2 + direction a b (axis 1) ^ 2 = a ^ 2 + b ^ 2 := by
  simp [direction_apply, axis, face, CornerRate.tangent,
    cos_add_pi_div_two, sin_add_pi_div_two, sin_pi_div_four, cos_pi_div_four]
  linear_combination ((a^2+b^2)/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private lemma lap_cos_sub (L M : Plane →L[ℝ] ℝ) (a b : ℝ) (x : Plane) :
    lap (fun p => cos (L p + a) - cos (M p + b)) x =
      -cos (L x + a) * (L (axis 0) ^ 2 + L (axis 1) ^ 2) +
        cos (M x + b) * (M (axis 0) ^ 2 + M (axis 1) ^ 2) := by
  have h₁ (i : Fin 2) : D i (fun p => cos (L p + a) - cos (M p + b)) =
      fun p => -sin (L p + a) * L (axis i) - -sin (M p + b) * M (axis i) := by
    funext p
    erw [D, (((L.hasFDerivAt (x:=p)).add_const a).cos.sub
      ((M.hasFDerivAt (x:=p)).add_const b).cos).fderiv]
    simp
  have h₂ (i : Fin 2) : D i (D i (fun p => cos (L p + a) - cos (M p + b))) x =
      -cos (L x + a) * L (axis i) ^ 2 + cos (M x + b) * M (axis i) ^ 2 := by
    erw [h₁, D, ((((L.hasFDerivAt (x:=x)).add_const a).sin.neg.mul_const (L (axis i))).sub
      (((M.hasFDerivAt (x:=x)).add_const b).sin.neg.mul_const (M (axis i)))).fderiv]
    simp
    ring
  rw [lap, Pi.add_apply, h₂, h₂]
  ring

lemma wave_cos (m n : ℕ) :
    wave m n = fun p => cos (direction (m*π) (-(n*π)) p + (m*π-n*π)/2) -
      cos (direction (m*π) (n*π) p + (m*π+n*π)/2) := by
  funext p
  rw [show direction (m*π) (-(n*π)) p + (m*π-n*π)/2 = m*π*X p - n*π*Y p by
        rw [X, Y, direction_apply]; ring,
      show direction (m*π) (n*π) p + (m*π+n*π)/2 = m*π*X p + n*π*Y p by
        rw [X, Y, direction_apply]; ring,
      cos_sub, cos_add, wave]
  ring

lemma wave_smooth (m n : ℕ) : ContDiff ℝ ∞ (wave m n) := by
  rw [wave_cos]
  fun_prop

lemma lap_wave (m n : ℕ) (x : Plane) :
    lap (wave m n) x = -(π^2 * ((m:ℝ)^2 + (n:ℝ)^2)) * wave m n x := by
  rw [wave_cos, lap_cos_sub, direction_sq, direction_sq]
  ring

end Polygon.Square.Domain
