import Polygon.OrbitWordParamConeLinePass

/-! # Lengths along a dilation of a point about a cone tip -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


/-- Squared length as a quadratic in the positive dilation factor. -/
abbrev Coeff := ℝ × ℝ × ℝ

def squareAt (a : Coeff) (u : ℝ) :=
  a.1 * exp u ^ 2 + 2 * a.2.1 * exp u + a.2.2

def distanceAt (a : Coeff) (u : ℝ) := √(squareAt a u)

def speed (a : Coeff) (u : ℝ) :=
  (a.1 * exp u ^ 2 + a.2.1 * exp u) / distanceAt a u

lemma radial_derivative (a : Coeff) (u : ℝ) (ha : 0 < squareAt a u) :
    HasDerivAt (distanceAt a) (speed a u) u := by
  have hd := (((((Real.hasDerivAt_exp u).pow 2).const_mul a.1).add
    ((Real.hasDerivAt_exp u).const_mul (2*a.2.1))).add_const a.2.2).sqrt ha.ne'
  convert hd using 1 <;> first | rfl | (simp [speed,distanceAt,squareAt]; ring)

abbrev Profile := Coeff × Coeff × ℝ × ℝ
def p (z : Profile) := z.2.2.1
def q (z : Profile) := z.2.2.2
def Transverse (z : Profile) (u : ℝ) :=
  0 < squareAt z.1 u ∧ 0 < squareAt z.2.1 u ∧ p z ≠ 0 ∧ q z ≠ 0 ∧
    p z * speed z.1 u + q z * speed z.2.1 u ≠ 0

lemma speed_cont {a : Coeff} {u : ℝ} (ha : 0 < squareAt a u) :
    ContinuousAt (Function.uncurry speed) (a,u) := by
  have h : distanceAt a u ≠ 0 := (sqrt_pos.mpr ha).ne'
  unfold Function.uncurry speed
  exact (show ContinuousAt (fun x : Coeff × ℝ =>
    x.1.1 * exp x.2 ^ 2 + x.1.2.1 * exp x.2) (a,u) by fun_prop).div
      (show ContinuousAt (fun x : Coeff × ℝ => distanceAt x.1 x.2) (a,u) by
        unfold distanceAt squareAt; fun_prop) h

end Polygon.Transfer.NormalForm.Sectors.Radial
