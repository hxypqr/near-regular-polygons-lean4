import Polygon.SharpTruncateEnergy

/-! # Subexponential growth of local bounds sufficient for heat sampling -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace


def UniformDecay {P : Body} (D : Basis P P P) (c : Plane) (ν : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : ℕ, ∀ᵐ x ∂volume,
    x ∈ closedBall c (2*h) → ‖D.modes.u j x‖ ≤ (B * Real.exp (t * eigen P j)) * h^ν

theorem exp_dom (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1+x)^n ≤ C * exp (t*x) := by
  refine ⟨(n.factorial:ℝ)/t^n * exp t, by positivity, ?_⟩
  intro x hx
  have h := pow_div_factorial_le_exp (t*(1+x)) (by positivity) n
  rw [mul_pow,div_le_iff₀ (by positivity),mul_comm (t^n)] at h
  refine ((le_div_iff₀ (by positivity : 0 < t^n)).mpr h).trans_eq ?_
  rw [show t*(1+x) = t + t*x by ring,exp_add]
  ring

end Polygon.Sharp.Truncate
