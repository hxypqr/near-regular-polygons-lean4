import Polygon.OrbitSquareCoordPhysical

/-! # Quadratic expansion of the contravariant energy coefficients -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted

def jac (d e j k t : ℝ) := 1 + d*t + e*t^2 + j*t^3 + k*t^4
def numerator (a b c j k d e t : ℝ) :=
  a + (b+a*d)*t + (c+b*d+a*e)*t^2 + j*t^3 + k*t^4
def remPoly (a b c j k d e g h t : ℝ) :=
  j - a*g - b*e - c*d + (k - a*h - b*g - c*e)*t - (b*h+c*g)*t^2 - c*h*t^3

lemma quotient (a b c j k d e g h t : ℝ) (hn : jac d e g h t ≠ 0) :
    numerator a b c j k d e t / jac d e g h t =
    a + t*b + t^2*c + t^3 * (remPoly a b c j k d e g h t / jac d e g h t) := by
  field_simp
  unfold numerator remPoly jac
  ring

def jac1 (u v x y : ℝ) := 2 * (u*y+v*x)
def jac3 (a b z u v x y : ℝ) := 2*u*y*(a-b)+2*v*x*(a+b)-z*(u*x+v*y)
def jac4 (a b z : ℝ) := a^2-b^2-z^2/4
def wgt (x y : ℝ) := 4*(x^2+y^2)

def m11 (a b u y t : ℝ) := 1+2*y*u*t+(a+b)*t^2
def m12 (z u x t : ℝ) := 2*x*u*t+z/2*t^2
def m21 (z v y t : ℝ) := 2*y*v*t+z/2*t^2
def m22 (a b v x t : ℝ) := 1+2*x*v*t+(a-b)*t^2

lemma det_expansion (a b z u v x y t : ℝ) :
    m11 a b u y t * m22 a b v x t - m21 z v y t * m12 z u x t =
    jac (jac1 u v x y) (2*a) (jac3 a b z u v x y) (jac4 a b z) t := by
  unfold m11 m22 m21 m12 jac jac1 jac3 jac4
  ring

lemma xx_expansion (a b z u v x y t : ℝ) :
    m12 z u x t * m12 z u x t + m22 a b v x t * m22 a b v x t =
    numerator 1 (2*(v*x-u*y)) (wgt x y * u^2 - 2*b)
      (2*x*u*z+4*x*v*(a-b)) (z^2/4+(a-b)^2) (jac1 u v x y) (2*a) t := by
  unfold m12 m22 numerator jac1 wgt
  ring

lemma yy_expansion (a b z u v x y t : ℝ) :
    m11 a b u y t * m11 a b u y t + m21 z v y t * m21 z v y t =
    numerator 1 (2*(u*y-v*x)) (wgt x y * v^2 + 2*b)
      (2*y*v*z+4*y*u*(a+b)) (z^2/4+(a+b)^2) (jac1 u v x y) (2*a) t := by
  unfold m11 m21 numerator jac1 wgt
  ring

lemma xy_expansion (a b z u v x y t : ℝ) :
    -(m11 a b u y t * m12 z u x t + m21 z v y t * m22 a b v x t) =
    numerator 0 (-2*(u*x+v*y)) (wgt x y * u*v - z)
      (-(y*u*z+x*v*z+2*x*u*(a+b)+2*y*v*(a-b))) (-a*z) (jac1 u v x y) (2*a) t := by
  unfold m11 m12 m21 m22 numerator jac1 wgt
  ring

end Polygon.OrbitFactor.Quad.Weighted
