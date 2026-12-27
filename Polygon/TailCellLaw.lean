import Polygon.TailFanChange

/-! # The real Dirichlet and mass integrals against the affine coefficients -/
noncomputable section
namespace Polygon.Tail.Physical
open OrbitMark OrbitFactor Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

variable {X Y Z : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {n : ℕ} [NeZero n]

omit [CompleteSpace X] [CompleteSpace Z] in
def increment (x y : X →L[ℝ] Z) (p : space n) (i : Fin n) (u v : X) : ℝ :=
  let a := 1 + Fan.component i 0 0 p
  let b := Fan.component i 0 1 p
  let c := Fan.component i 1 0 p
  let d := 1 + Fan.component i 1 1 p
  ((d*d+b*b) / jac p i - 1) * ⟪x v,x u⟫_ℝ -
  ((d*c+b*a) / jac p i) * (⟪x v,y u⟫_ℝ + ⟪y v,x u⟫_ℝ) +
  ((c*c+a*a) / jac p i - 1) * ⟪y v,y u⟫_ℝ

lemma component_coe (p : space n) (i : Fin n) (r c : Fin 2) :
    Fan.entry i r c (Fan.chart n p) = (Fan.component i r c p : ℂ) := rfl

set_option maxHeartbeats 700000 in
lemma one_piece (x y : X →L[ℝ] Z) (m : Y →L[ℝ] Z) (p : space n) (i : Fin n)
    (u v : X) (w t : Y) :
    ⟪CX.realPart v,Fan.stiffness (assemble x y m) i (Fan.chart n p) (CX.realPart u)⟫_ℂ =
      (increment x y p i u v : ℂ) ∧
    ⟪CX.realPart t,((Fan.det (Fan.chart n p) i - 1) • (assemble x y m).mass)
      (CX.realPart w)⟫_ℂ = (((jac p i-1) * ⟪m t,m w⟫_ℝ : ℝ) : ℂ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := assembled x y m u v w t
  simp only [Fan.stiffness,add_apply,sub_apply,smul_apply,inner_add_right,
    inner_sub_right,inner_smul_right,h₁,h₂,h₃,h₄,component_coe,jac_coe,increment]
  push_cast
  exact ⟨rfl,rfl⟩

end Polygon.Tail.Physical
