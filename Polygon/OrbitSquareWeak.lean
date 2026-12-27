import Polygon.OrbitSquareReduced

/-! # The inhomogeneous weak equation and the second variation -/
noncomputable section
namespace Polygon.Square.System
open Real InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable [CompleteSpace E] (D : System R B I)


variable (m n : ℕ) (L : E →L[ℝ] ℝ)


theorem reduced_pair (k : Mode) :
    ⟪I (D.sine k), I (D.reduced m n L)⟫ = L (D.sine k) / (level k - Frequency m n) := by
  have hs := ((D.reduced_series m n L).mapL I).mapL (innerSL ℝ (I (D.sine k)))
  apply hs.unique
  apply (hasSum_ite_eq' k (L (D.sine k) / (level k - Frequency m n))).congr_fun
  intro j
  rw [innerSL_apply_apply, map_smul, real_inner_smul_right, D.sine_pair]
  by_cases h : k = j <;> simp [h]

theorem reduced_eval (G : E →L[ℝ] ℝ) :
    HasSum (fun k => L (D.sine k) * G (D.sine k) / (level k - Frequency m n))
      (G (D.reduced m n L)) := by
  apply ((D.reduced_series m n L).mapL G).congr_fun
  intro k
  rw [map_smul, smul_eq_mul, div_mul_eq_mul_div]

theorem reduced_weak (hz : ∀ k, level k = Frequency m n → L (D.sine k) = 0) (v : E) :
    ⟪D.reduced m n L,v⟫ - Frequency m n * ⟪I (D.reduced m n L), I v⟫ = L v := by
  let x := D.reduced m n L
  let T : E →L[ℝ] ℝ :=
    innerSL ℝ x - Frequency m n • (innerSL ℝ (I x)).comp I
  have ht (k : Mode) : T (D.sine k) = L (D.sine k) := by
    change ⟪D.reduced m n L,D.sine k⟫ - Frequency m n *
      ⟪I (D.reduced m n L), I (D.sine k)⟫ = _
    rw [real_inner_comm, real_inner_comm (I (D.sine k)), D.sine_weak, ← sub_mul,
      D.reduced_pair]
    by_cases he : level k = Frequency m n
    · rw [hz k he, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ (sub_ne_zero.mpr he)
  change T v = L v
  apply ((D.expansion v).mapL T).unique
  apply ((D.expansion v).mapL L).congr_fun
  intro k
  rw [map_smul, map_smul, ht]

end Polygon.Square.System
