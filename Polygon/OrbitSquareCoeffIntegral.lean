import Polygon.OrbitSquareCoeffEntries
import Polygon.OrbitSquareFormsExpansion
import Polygon.OrbitSquareFormsConstant

/-! # Integrating the coefficient expansions -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open MeasureTheory Filter Topology Square Square.Domain Tail.Physical
open scoped RealInnerProductSpace

variable {R : Body}

def expr (a b c d : Plane → ℝ) (F G : H R) (p : Plane) :=
  a p * dx F p * dx G p + b p * (dx F p * dy G p + dy F p * dx G p) +
    c p * dy F p * dy G p + d p * embed R F p * embed R G p

def base (Λ : ℝ) (F G : H R) := expr (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => -Λ) F G
def lin (x : Params) (Λ : ℝ) (F G : H R) :=
  expr (xx₁ x) (xy₁ x) (yy₁ x) (fun p => -Λ*j₁ x p) F G
def quad (x : Params) (Λ : ℝ) (F G : H R) :=
  expr (xx₂ x) (xy₂ x) (yy₂ x) (fun _ => -2*dilation x*Λ) F G
def rest (x : Params) (Λ t : ℝ) (F G : H R) :=
  expr (rx x t) (rz x t) (ry x t) (mRem x Λ t) F G

theorem base_int (Λ : ℝ) (F G : H R) :
    IntegrableOn (base Λ F G) R.pts :=
  squareForm_integrable continuousOn_const continuousOn_const continuousOn_const continuousOn_const F G

theorem lin_int (x : Params) (Λ : ℝ) (F G : H R) :
    IntegrableOn (lin x Λ F G) R.pts := by
  apply squareForm_integrable (w₁:=xx₁ x) (w₂:=xy₁ x) (w₃:=yy₁ x)
    (w₄:=fun p => -Λ*j₁ x p)
  all_goals apply Continuous.continuousOn
  · unfold xx₁; fun_prop
  · unfold xy₁; fun_prop
  · unfold yy₁; fun_prop
  · unfold j₁ jac1; fun_prop

theorem quad_int (x : Params) (Λ : ℝ) (F G : H R) :
    IntegrableOn (quad x Λ F G) R.pts := by
  apply squareForm_integrable (w₁:=xx₂ x) (w₂:=xy₂ x) (w₃:=yy₂ x)
    (w₄:=fun _ => -2*dilation x*Λ)
  all_goals apply Continuous.continuousOn
  · unfold xx₂ wt wgt; fun_prop
  · unfold xy₂ wt wgt; fun_prop
  · unfold yy₂ wt wgt; fun_prop
  · fun_prop

theorem rest_int (x : Params) (Λ t : ℝ) (F G : H R) :
    IntegrableOn (rest x Λ t F G) R.pts :=
  squareForm_integrable ((uniform_x R x).1 t).continuousOn ((uniform_z R x).1 t).continuousOn
    ((uniform_y R x).1 t).continuousOn ((uniform_m R x Λ).1 t).continuousOn F G

theorem base_val (Λ : ℝ) (F G : H R) :
    (∫ p in R.pts, base Λ F G p) = ⟪F,G⟫ - Λ * ⟪embed R F,embed R G⟫ := by
  rw [base_pencil_eq_integral]
  apply integral_congr_ae
  filter_upwards with p
  unfold base expr
  ring

theorem lin_val (x : Params) (Λ : ℝ) (F G : H R) :
    (∫ p in R.pts, lin x Λ F G p) = firstForm (bendX x) (bendY x) Λ F G := by
  rw [firstForm_eq_integral]
  apply integral_congr_ae
  filter_upwards with p
  simp only [lin,expr,xx₁,xy₁,yy₁,j₁,jac1,Physical.axis₁_apply,Physical.axis₂_apply,Square.Domain.density,Sine.center]

theorem quad_val (x : Params) (Λ : ℝ) (F G : H R) :
    (∫ p in R.pts, quad x Λ F G p) =
      affineForm (dilation x) (stretchAxis x) (shearAxis x) Λ F G +
      direct (bendX x) (bendY x) F G := by
  rw [secondForm_eq_integral]
  apply integral_congr_ae
  filter_upwards with p
  simp only [quad,expr,xx₂,xy₂,yy₂,wt,wgt,Physical.axis₁_apply,Physical.axis₂_apply,Square.Domain.weight,Sine.center]
  ring

end Polygon.OrbitFactor.Quad.Weighted
