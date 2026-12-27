import Polygon.TailFanIntegral
import Polygon.TailRealChange

/-! # The inverse-transpose rule in the Dirichlet integral -/
noncomputable section
namespace Polygon.Tail.Physical
open MeasureTheory Filter OrbitMark
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {R : Body}

set_option maxHeartbeats 800000 in
lemma algebra {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d J : ℝ) (hj : J = a*d-b*c) (hne : J ≠ 0)
    (u v w z : E) :
    let x := a • u + c • v
    let y := b • u + d • v
    let r := a • w + c • z
    let s := b • w + d • z
    J * (⟪u,w⟫ + ⟪v,z⟫) =
      ⟪x,r⟫ + ⟪y,s⟫ + (((d*d+b*b)/J-1)*⟪x,r⟫ -
        ((d*c+b*a)/J)*(⟪x,s⟫+⟪y,r⟫) + ((c*c+a*a)/J-1)*⟪y,s⟫) := by
  dsimp only
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  field_simp
  rw [hj]
  ring

lemma inner_restrict (i : Fin n) (v w : M) :
    ⟪restrict i v,restrict i w⟫ = ∫ x in cell i, v x * w x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (cell i) v,LpToLpRestrictCLM_coeFn ℝ (cell i) w]
    with x hv hw
  change restrict i v x = v x at hv
  change restrict i w x = w x at hw
  rw [hv,hw,Real.inner_apply,mul_comm]

lemma on_moved (hn : 3 ≤ n) {p : space n} {i : Fin n} (hj : 0 < jac p i)
    (v w : M) (x y : OnCell i)
    (hx : ∀ᵐ t ∂volume.restrict (cell i), x t = v (Fan.forward p i t))
    (hy : ∀ᵐ t ∂volume.restrict (cell i), y t = w (Fan.forward p i t)) :
    (∫ t in Fan.moved p i, v t * w t) = jac p i * ⟪x,y⟫ := by
  rw [Fan.substitution hn hj,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hx,hy] with t h₁ h₂
  rw [h₁,h₂,Real.inner_apply,mul_comm]

end Polygon.Tail.Physical
