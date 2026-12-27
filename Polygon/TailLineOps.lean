import Polygon.TailAction
import Polygon.TailRepresentation

/-! Contractive left multiplication in the bounded profile norm. -/
noncomputable section
namespace Polygon.Tail
open scoped InnerProductSpace

variable {F A : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup A] [NormedSpace ℂ A]

structure LineOps (F A : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup A] [NormedSpace ℂ A] where
  atPoint : Bool → ℝ → A →L[ℂ] Operators F
  continuous : ∀ q Y, Continuous (fun s => atPoint q s Y)
  norm : ∀ q s Y, ‖atPoint q s Y‖ ≤ ‖Y‖

namespace LineOps
variable (P : LineOps F A) (b : HilbertBasis ℕ ℂ F)

def fiber (q : Bool) (X : HS) (Y : A) : Fiber :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => leftCLM b (P.atPoint q s Y) X)
    ((leftCLM b).continuous.comp (P.continuous q Y) |>.clm_apply continuous_const)
    (‖X‖ * ‖Y‖) (by
      intro s
      rw [mul_comm]
      exact (left_bound b _ X).trans
        (mul_le_mul_of_nonneg_right (P.norm q s Y) (norm_nonneg _)))

lemma fiber_apply (q : Bool) (X : HS) (Y : A) (s : ℝ) :
    P.fiber b q X Y s = leftCLM b (P.atPoint q s Y) X := rfl

lemma fiber_norm (q : Bool) (X : HS) (Y : A) :
    ‖P.fiber b q X Y‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [mul_comm]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro s
  exact (left_bound b _ X).trans (mul_le_mul_of_nonneg_right (P.norm q s Y) (norm_nonneg _))

def bilinear : HS →ₗ[ℂ] A →ₗ[ℂ] Fibers where
  toFun X :=
    { toFun Y := (P.fiber b true X Y,P.fiber b false X Y)
      map_add' := by
        intro Y Z
        ext s <;> simp [fiber_apply]
      map_smul' := by
        intro c Y
        ext s <;> simp [fiber_apply] }
  map_add' := by
    intro X Y
    ext Z s <;> simp [fiber_apply]
  map_smul' := by
    intro c X
    ext Z s <;> simp [fiber_apply]

lemma op_bound (X : HS) (Y : A) : ‖P.bilinear b X Y‖ ≤ 1 * ‖X‖ * ‖Y‖ := by
  rw [one_mul,Prod.norm_def]
  exact max_le (P.fiber_norm b true X Y) (P.fiber_norm b false X Y)

def act : HS →L[ℂ] A →L[ℂ] Fibers :=
  (P.bilinear b).mkContinuous₂ 1 (P.op_bound b)

lemma bound : ‖P.act b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (P.op_bound b X)

lemma entries (X : HS) (Y : A) (q : Bool) (s : ℝ) (i j : ℕ) :
    matrix q s (P.act b X Y) (i,j) = ⟪b i,P.atPoint q s Y (col b X j)⟫_ℂ := by
  cases q <;> rfl

end LineOps
end Polygon.Tail
