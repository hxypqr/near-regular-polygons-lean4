import Polygon.CapacityRellich

/-! Weak limits preserve uniform distance estimates to any fixed
comparison field. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Topology Set Metric
open scoped RealInnerProductSpace

theorem distance_limit {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (T : V →L[ℝ] W) (b : W) {v : ℕ → V} {z : V} {a : ℕ → ℝ} {L : ℝ}
    (h : ∀ u : V, Tendsto (fun i => ⟪v i,u⟫) atTop (𝓝 ⟪z,u⟫))
    (hb : ∀ i, ‖T (v i) - b‖ ≤ a i) (ha : Tendsto a atTop (𝓝 L)) :
    ‖T z - b‖ ≤ L := by
  let y := T z - b
  have hx := h (T.adjoint y)
  simp only [ContinuousLinearMap.adjoint_inner_right] at hx
  have hy := hx.sub_const ⟪b,y⟫
  simp only [← inner_sub_left] at hy
  have ht : ⟪y,y⟫ ≤ L * ‖y‖ :=
    le_of_tendsto_of_tendsto hy (ha.mul_const _) (Eventually.of_forall fun i =>
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg y)))
  rw [real_inner_self_eq_norm_sq,sq] at ht
  rcases (norm_nonneg y).eq_or_lt with he|hp
  · exact he.symm.trans_le (ge_of_tendsto ha
      (Eventually.of_forall fun i => (norm_nonneg _).trans (hb i)))
  exact le_of_mul_le_mul_right ht hp

end Polygon.Capacity.Dirichlet
