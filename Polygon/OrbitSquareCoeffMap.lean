import Polygon.OrbitSquareMapForms
import Polygon.OrbitSquareWeightProfile
import Polygon.OrbitSquareRayTaylor

/-! # The derivative of the bilinear map along a weighted curve -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Filter Topology Physical
open scoped RealInnerProductSpace

def dilation (x : Params) := c * x 0

def p11 (x : Params) (p : Plane) (t : ℝ) :=
  1 + 2 * axis₂ p * bendX x * t + (dilation x + stretchAxis x) * t^2

def p21 (x : Params) (p : Plane) (t : ℝ) :=
  2 * axis₂ p * bendY x * t + shearAxis x / 2 * t^2

def p12 (x : Params) (p : Plane) (t : ℝ) :=
  2 * axis₁ p * bendX x * t + shearAxis x / 2 * t^2

def p22 (x : Params) (p : Plane) (t : ℝ) :=
  1 + 2 * axis₁ p * bendY x * t + (dilation x - stretchAxis x) * t^2

lemma frame_add (a b c d t : ℝ) :
    frame a b + t • frame c d = frame (a+t*c) (b+t*d) := by
  ext i
  fin_cases i <;> simp [frame] <;> ring

lemma curve_coords (x : Params) (t : ℝ) :
    l (curve x t) = 1 + dilation x*t^2 ∧
    b (curve x t) = stretchAxis x*t^2 ∧ z (curve x t) = shearAxis x*t^2 ∧
    u (curve x t) = bendX x*t ∧ v (curve x t) = bendY x*t := by
  simp [curve,l,a,b,z,u,v,coord,dilation,stretchAxis,shearAxis,bendX,bendY]
  all_goals repeat' constructor
  all_goals ring

lemma columns (x : Params) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Plane,
      column₁ (curve x t) p = frame (p11 x p t) (p21 x p t) ∧
      column₂ (curve x t) p = frame (p12 x p t) (p22 x p t) := by
  filter_upwards [(curve_tendsto x).eventually positive] with t ht p
  obtain ⟨ha,hb,hz,hu,hv⟩ := curve_coords x t
  simp only [column₁,column₂,diffSquare_apply,axis₁_frame,axis₂_frame,one_smul,zero_smul,
    zero_add,add_zero]
  rw [← cross_eq ht.ne']
  simp only [colA,colB,cross,frame_add,ha,hb,hz,hu,hv,p11,p21,p12,p22]
  constructor <;> congr 1 <;> ring

def detPoly (x : Params) (p : Plane) (t : ℝ) :=
  p11 x p t * p22 x p t - p21 x p t * p12 x p t

lemma density_eq (x : Params) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Plane, density (curve x t) p = detPoly x p t := by
  filter_upwards [columns x] with t ht p
  rw [← column_wedge,(ht p).1,(ht p).2,frame_wedge]
  rfl

end Polygon.OrbitFactor.Quad.Weighted
