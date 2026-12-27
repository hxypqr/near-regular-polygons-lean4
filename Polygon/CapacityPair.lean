import Mathlib

/-! The variational identities for two nested Dirichlet spaces. The Hilbert
spaces H and V model the ambient L² and energy spaces on a common disk. -/
noncomputable section
namespace Polygon.Capacity
open Filter Finset
open scoped RealInnerProductSpace Topology

variable (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Weak inverse equations, orthonormal eigenfamilies, and the spectral
expansion for the inner domain. Neither eigenfamily needs to be complete
on the ambient disk. -/
structure Pair (x y : ℕ → ℝ) where
  Q : Submodule ℝ V
  K : Submodule ℝ V
  nested : K ≤ Q
  embed : V →L[ℝ] H
  q : H →L[ℝ] V
  k : H →L[ℝ] V
  q_mem : ∀ f, q f ∈ Q
  k_mem : ∀ f, k f ∈ K
  q_weak : ∀ f, ∀ w ∈ Q, ⟪q f, w⟫ = ⟪f, embed w⟫
  k_weak : ∀ f, ∀ w ∈ K, ⟪k f, w⟫ = ⟪f, embed w⟫
  u : ℕ → H
  v : ℕ → H
  ou : Orthonormal ℝ u
  ov : Orthonormal ℝ v
  outer : ∀ j, embed (q (u j)) = (x j)⁻¹ • u j
  inner_eigen : ∀ j, embed (k (v j)) = (y j)⁻¹ • v j
  expansion : ∀ f, Tendsto (fun n => ∑ j ∈ range n, (y j)⁻¹ * ⟪v j,f⟫^2)
    atTop (𝓝 ⟪f,embed (k f)⟫)

namespace Pair
variable {H V} {x y : ℕ → ℝ} (P : Pair H V x y)

def A := P.embed.comp P.q
def B := P.embed.comp P.k
def D := P.A - P.B

/-- Harmonic projection of an outer eigenfunction in the energy space. -/
def missing (j : ℕ) : V := x j • (P.q (P.u j) - P.k (P.u j))

def energy (j : ℕ) : ℝ := ‖P.missing j‖^2

def diag (j : ℕ) : ℝ := ⟪P.u j, P.D (P.u j)⟫

lemma orthogonal (f : H) {w : V} (hw : w ∈ P.K) : ⟪P.q f - P.k f, w⟫ = 0 := by
  rw [inner_sub_left, P.q_weak _ _ (P.nested hw), P.k_weak _ _ hw, sub_self]

lemma missing_orthogonal (j : ℕ) {w : V} (hw : w ∈ P.K) : ⟪P.missing j, w⟫ = 0 := by
  rw [missing, real_inner_smul_left, P.orthogonal _ hw, mul_zero]

lemma form (f g : H) : ⟪f,P.D g⟫ = ⟪P.q f-P.k f,P.q g-P.k g⟫ := by
  rw [inner_sub_right (P.q f - P.k f), P.orthogonal _ (P.k_mem g), sub_zero,
    real_inner_comm (P.q g), P.q_weak _ _ (P.Q.sub_mem (P.q_mem f) (P.nested (P.k_mem f)))]
  change ⟪f,P.embed (P.q g) - P.embed (P.k g)⟫ = _
  rw [map_sub,inner_sub_right,inner_sub_right]
  rw [← P.q_weak _ _ (P.q_mem g), ← P.k_weak _ _ (P.k_mem g),
    ← P.q_weak _ _ (P.q_mem f), ← P.k_weak _ _ (P.k_mem f),
    real_inner_comm (P.q g), real_inner_comm (P.k g)]

lemma positive (f : H) : 0 ≤ ⟪f,P.D f⟫ := by
  rw [P.form,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

lemma energy_eq (j : ℕ) : P.energy j = (x j)^2 * P.diag j := by
  rw [energy, missing, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, diag, P.form,
    real_inner_self_eq_norm_sq]

lemma diag_eq (j : ℕ) :
    P.diag j = (x j)⁻¹ - ⟪P.u j, P.B (P.u j)⟫ := by
  change ⟪P.u j,P.embed (P.q (P.u j))-P.B (P.u j)⟫ = _
  rw [P.outer, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    P.ou.norm_eq_one, one_pow, mul_one]

lemma B_row (j : ℕ) (f : H) : ⟪P.v j,P.B f⟫ = (y j)⁻¹ * ⟪P.v j,f⟫ := by
  change ⟪P.v j,P.embed (P.k f)⟫ = _
  rw [← P.k_weak _ _ (P.k_mem f),real_inner_comm (P.k f),
    P.k_weak _ _ (P.k_mem _),P.inner_eigen,real_inner_smul_right,real_inner_comm f]

/-- Positivity gives a relative error estimate, not just an absolute one. -/
theorem residual_sq (f : H) : ‖P.D f‖^2 ≤ ‖P.D‖ * ⟪f,P.D f⟫ := by
  by_cases hz : ‖P.D f‖ = 0
  · rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (norm_nonneg _) (P.positive _)
  have h₁ : ‖P.D f‖^2 ≤ ‖P.q (P.D f)-P.k (P.D f)‖ * ‖P.q f-P.k f‖ := by
    rw [← real_inner_self_eq_norm_sq,P.form]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have h₂ : ‖P.q (P.D f)-P.k (P.D f)‖^2 ≤ ‖P.D f‖^2 * ‖P.D‖ := by
    rw [← real_inner_self_eq_norm_sq,← P.form]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [sq,mul_assoc,mul_comm ‖P.D f‖ ‖P.D‖]
    exact mul_le_mul_of_nonneg_left (P.D.le_opNorm _) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hz)
  rw [← sq, P.form,real_inner_self_eq_norm_sq,← mul_assoc]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

end Pair
end Polygon.Capacity

