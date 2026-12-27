import Polygon.CapacityCompact

/-! A bounded outer eigenvalue suffices for decay of its projection
energy. This also applies before any simplicity assertion. -/
noncomputable section
namespace Polygon.Capacity
open Filter
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)}

theorem CompactInput.energy_zero (C : CompactInput P) {j : ℕ} {A : ℝ}
    (h : ∀ᶠ i in atTop, |x i j| ≤ A) :
    Tendsto (fun i => (P i).energy j) atTop (𝓝 0) := by
  have ht := C.op_zero.const_mul (A^2)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ht
  filter_upwards [h] with i hi
  rw [(P i).energy_eq]
  have hu := (P i).ou.norm_eq_one j
  have h₁ : (P i).diag j ≤ ‖(P i).D‖ := by
    unfold Pair.diag
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [hu,one_mul]
    simpa only [hu,mul_one] using (P i).D.le_opNorm ((P i).u j)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h₂
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

end Polygon.Capacity
