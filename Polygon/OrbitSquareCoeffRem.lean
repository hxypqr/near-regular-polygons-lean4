import Polygon.OrbitSquareCoeffPoly
import Polygon.OrbitSquareCoeffMap

/-! # Continuous remainders of the four pullback coefficients -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Physical Filter Topology Set

def j₁ (x : Params) (p : Plane) := jac1 (bendX x) (bendY x) (axis₁ p) (axis₂ p)
def j₃ (x : Params) (p : Plane) :=
  jac3 (dilation x) (stretchAxis x) (shearAxis x) (bendX x) (bendY x) (axis₁ p) (axis₂ p)
def j₄ (x : Params) := jac4 (dilation x) (stretchAxis x) (shearAxis x)
def wt (p : Plane) := wgt (axis₁ p) (axis₂ p)
def xx₁ (x : Params) (p : Plane) := 2 * (bendY x * axis₁ p - bendX x * axis₂ p)
def yy₁ (x : Params) (p : Plane) := 2 * (bendX x * axis₂ p - bendY x * axis₁ p)
def xy₁ (x : Params) (p : Plane) := -2 * (bendX x * axis₁ p + bendY x * axis₂ p)
def xx₂ (x : Params) (p : Plane) := wt p * bendX x ^ 2 - 2 * stretchAxis x
def yy₂ (x : Params) (p : Plane) := wt p * bendY x ^ 2 + 2 * stretchAxis x
def xy₂ (x : Params) (p : Plane) := wt p * bendX x * bendY x - shearAxis x

def xx₃ (x : Params) (p : Plane) :=
  2*axis₁ p*bendX x*shearAxis x+4*axis₁ p*bendY x*(dilation x-stretchAxis x)
def yy₃ (x : Params) (p : Plane) :=
  2*axis₂ p*bendY x*shearAxis x+4*axis₂ p*bendX x*(dilation x+stretchAxis x)
def xy₃ (x : Params) (p : Plane) :=
  -(axis₂ p*bendX x*shearAxis x+axis₁ p*bendY x*shearAxis x+
    2*axis₁ p*bendX x*(dilation x+stretchAxis x)+2*axis₂ p*bendY x*(dilation x-stretchAxis x))
def xx₄ (x : Params) := shearAxis x^2/4+(dilation x-stretchAxis x)^2
def yy₄ (x : Params) := shearAxis x^2/4+(dilation x+stretchAxis x)^2
def xy₄ (x : Params) := -dilation x*shearAxis x

def dRem (x : Params) (t : ℝ) (p : Plane) :=
  j₁ x p + 2*dilation x*t + j₃ x p*t^2 + j₄ x*t^3
def mRem (x : Params) (Λ t : ℝ) (p : Plane) := -Λ * (j₃ x p + j₄ x*t)

def rem (x : Params) (a : ℝ) (b c e : Plane → ℝ) (f t : ℝ) (p : Plane) :=
  remPoly a (b p) (c p) (e p) f (j₁ x p) (2*dilation x) (j₃ x p) (j₄ x) t /
    max (1/2) (detPoly x p t)
def rx (x : Params) := rem x 1 (xx₁ x) (xx₂ x) (xx₃ x) (xx₄ x)
def ry (x : Params) := rem x 1 (yy₁ x) (yy₂ x) (yy₃ x) (yy₄ x)
def rz (x : Params) := rem x 0 (xy₁ x) (xy₂ x) (xy₃ x) (xy₄ x)

lemma detPoly_eq (x : Params) (p : Plane) (t : ℝ) :
    detPoly x p t = jac (j₁ x p) (2*dilation x) (j₃ x p) (j₄ x) t :=
  det_expansion (dilation x) (stretchAxis x) (shearAxis x)
    (bendX x) (bendY x) (axis₁ p) (axis₂ p) t

lemma det_rem (x : Params) (p : Plane) (t : ℝ) :
    detPoly x p t = 1 + t * dRem x t p := by
  rw [detPoly_eq,jac,dRem]; ring

end Polygon.OrbitFactor.Quad.Weighted
