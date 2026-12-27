import Polygon.CapacityWeakProduct

/-! # Localizing a single weak Dirichlet eigenfunction

The exact energy identity tests the weak equation with the square of
the cutoff. Its error term contains no derivatives of the mode. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

variable {P : Body} {f : Plane → ℝ} (M : Multiplier f)

lemma deriv_commute (u : Strict.Scalar) :
    M.deriv (M.scalar u) = M.vector (M.deriv u) := by
  apply Lp.ext
  filter_upwards [M.deriv_eq (M.scalar u),M.vector_eq (M.deriv u),M.scalar_eq u,
    M.deriv_eq u] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_smul]

lemma scalar_symmetric (u v : Strict.Scalar) :
    ⟪u,M.scalar v⟫ = ⟪M.scalar u,v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.scalar_eq v,M.scalar_eq u] with x h₁ h₂
  rw [h₁,h₂,Real.inner_apply,Real.inner_apply]
  ring

lemma vector_symmetric (u v : Strict.Vector) :
    ⟪u,M.vector v⟫ = ⟪M.vector u,v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.vector_eq v,M.vector_eq u] with x h₁ h₂
  rw [h₁,h₂,real_inner_smul_left,real_inner_smul_right]

theorem localized_energy (hf : Trials.Smooth f) {z : Strict.Pair} {a : ℝ}
    (hz : z ∈ Strict.H0 P) (hw : Strict.Weak P z a) :
    ‖(M.act z).2‖^2 = a * ‖M.scalar z.1‖^2 + ‖M.deriv z.1‖^2 := by
  have h := hw _ (M.preserves hf (M.preserves hf hz))
  change ⟪z.2,M.vector (M.vector z.2 + M.deriv z.1) + M.deriv (M.scalar z.1)⟫ =
    a * ⟪z.1,M.scalar (M.scalar z.1)⟫ at h
  rw [deriv_commute M,inner_add_right,vector_symmetric M,vector_symmetric M,
    inner_add_right,real_inner_self_eq_norm_sq,scalar_symmetric M,
    real_inner_self_eq_norm_sq] at h
  change ‖M.vector z.2 + M.deriv z.1‖^2 = _
  rw [norm_add_sq_real]
  linarith only [h]

end Polygon.Sharp.Truncate

