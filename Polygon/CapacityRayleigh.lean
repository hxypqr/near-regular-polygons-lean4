import Polygon.CapacityChoice
import Polygon.CapacityTrialOpen

/-! The first n+1 maximizing directions have the sharp strict bound
on their entire span. -/
noncomputable section
namespace Polygon.Capacity.Maximal
open Finset
open scoped RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace E] [CompleteSpace H]
    {T : E →L[ℝ] H} {u : ℕ → E} {n : ℕ}

omit [CompleteSpace E] [CompleteSpace H] in
lemma Chain.coeff (h : Chain T u) (c : Fin n → ℝ) (i : Fin n) :
    ⟪u i.val,∑ j, c j • u j.val⟫ = c i := by
  rw [inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,(h i.val).2.1,one_pow,mul_one]
  · intro j _ hne
    rw [real_inner_smul_right,h.orthogonal (fun he => hne (Fin.ext he.symm)),mul_zero]
  simp

lemma Chain.bound (h : Chain T u) (c : Fin (n+1) → ℝ) :
    ‖T (u n)‖^2 * ‖∑ j, c j • u j.val‖^2 ≤ ‖T (∑ j, c j • u j.val)‖^2 := by
  let z := ∑ j, c j • u j.val
  have ht : ⟪T z,T z⟫ = ∑ i, ⟪T (c i • u i.val),T z⟫ := by
    rw [← sum_inner,← map_sum]
  have he : ⟪z,z⟫ = ∑ i, ⟪c i • u i.val,z⟫ := by rw [← sum_inner]
  change ‖T (u n)‖^2 * ‖z‖^2 ≤ ‖T z‖^2
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (T z),← real_inner_self_eq_norm_sq z,
    he,ht,mul_sum,real_inner_self_eq_norm_sq]
  apply sum_le_sum
  intro i _
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,h.mode]
  have hc : ⟪u i.val,z⟫ = c i := h.coeff c i
  rw [hc,mul_left_comm (c i),← sq]
  exact mul_le_mul_of_nonneg_right (h.decreasing (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)

theorem Chain.strict (h : Chain T u) (hi : Function.Injective T) {b : ℝ}
    (hb : (‖T (u n)‖^2)⁻¹ < b) :
    Trial T b (fun i : Fin (n+1) => u i.val) := by
  intro c hc
  let z := ∑ j, c j • u j.val
  have hn : T z ≠ 0 := by
    intro he
    have hh : z = 0 := hi (he.trans (map_zero T).symm)
    apply hc
    funext i
    have h₁ : ⟪u i.val,z⟫ = c i := h.coeff c i
    exact h₁.symm.trans (by rw [hh,inner_zero_right]; rfl)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hb (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  rw [le_inv_mul_iff₀ (h.positive hi n)]
  exact h.bound c

end Polygon.Capacity.Maximal
