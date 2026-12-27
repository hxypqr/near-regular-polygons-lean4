import Polygon.OrbitSquareWeak

/-! # Uniform energy estimate away from the selected eigenspace -/
noncomputable section
namespace Polygon.Square.System
open Real InnerProductSpace
open scoped RealInnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable [CompleteSpace E] (D : System R B I)


variable (m n : ℕ) (L : E →L[ℝ] ℝ)



lemma reduced_coord (k : Mode) :
    ⟪D.sineBasis k, D.reduced m n L⟫ = ratio m n k * L (D.sineBasis k) := by
  rw [sineBasis_apply]
  have hs := (D.multiplier_summable m n L).hasSum.mapL (innerSL ℝ (D.normSine k))
  apply hs.unique
  apply (hasSum_ite_eq' k (ratio m n k * L (D.normSine k))).congr_fun
  intro j
  rw [innerSL_apply_apply, real_inner_smul_right, orthonormal_iff_ite.mp D.normSine_pair]
  by_cases h : k = j <;> simp [h]

lemma parseval (v : E) :
    HasSum (fun k => ⟪D.sineBasis k,v⟫^2) (‖v‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  apply (D.sineBasis.hasSum_inner_mul_inner v v).congr_fun
  intro k
  rw [real_inner_comm v, sq]
  
theorem reduced_bound :
    ‖D.reduced m n L‖ ≤ (1+Square.energy m n) * ‖L‖ := by
  let y := (toDual ℝ E).symm L
  have hy : ‖y‖ = ‖L‖ := (toDual ℝ E).symm.norm_map _
  have hp : 0 ≤ 1+Square.energy m n := by unfold Square.energy; positivity
  have h₁ := D.parseval (D.reduced m n L)
  have h₂ := (D.parseval y).mul_left ((1+Square.energy m n)^2)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp (norm_nonneg _))).mp
  rw [mul_pow, ← hy, ← h₁.tsum_eq, ← h₂.tsum_eq]
  apply h₁.summable.tsum_le_tsum _ h₂.summable
  intro k
  rw [D.reduced_coord,real_inner_comm y,toDual_symm_apply,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by rw [abs_of_nonneg hp]; exact ratio_bound m n k)) (sq_nonneg _)

def defect (I : E →L[ℝ] F) (v : E) : E →L[ℝ] ℝ :=
  innerSL ℝ v - Frequency m n • (innerSL ℝ (I v)).comp I

end Polygon.Square.System
