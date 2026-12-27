import Polygon.CapacityCalculus

/-! The outer eigenfunction quotients are taken in a uniformly Lipschitz
extension to the containing space. Their derivatives need only be bounded. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}

def CompactInput.subseq (C : CompactInput P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    CompactInput (x := x ∘ φ) (y := y ∘ φ) (fun i => P (φ i)) where
  inclusion := C.inclusion
  fixed := fun i => C.fixed (φ i)
  tests := C.tests
  exhausted := fun v hv => hφ.tendsto_atTop.eventually (C.exhausted v hv)
  rellich := fun ψ hψ => C.rellich (φ ∘ ψ) (hφ.comp hψ)

structure Moving (D : Calculus C.inclusion Ω W) (g : ℕ → C(Ω,ℝ)) where
  stable : ∀ t, ∀ i, ∀ v ∈ (P i).K, D.mult t v ∈ (P i).K
  ratio : ℕ → ℕ → C(Ω,ℝ)
  quotient : ℕ → ℕ → V →ₗ[ℝ] V
  deriv : ℕ → ℕ → H →L[ℝ] W
  identifies : ∀ i j, quotient i j (x i 0 • (P i).q ((P i).u 0)) =
    x i j • (P i).q ((P i).u j)
  preserves : ∀ i j, ∀ v ∈ (P i).K, quotient i j v ∈ (P i).K
  leibniz : ∀ i j v, D.grad (quotient i j v) =
    D.scalar (ratio i j) (D.grad v) + deriv i j (C.inclusion v)
  bounded : ∀ j, ∃ A : ℝ, ∀ᶠ i in atTop, ‖deriv i j‖ ≤ A
  converges : ∀ j, Tendsto (fun i => ratio i j) atTop (𝓝 (g j))

variable {D : Calculus C.inclusion Ω W} {g : ℕ → C(Ω,ℝ)} (M : Moving D g)

theorem Moving.estimate (t : D.smooth) (i j : ℕ) (v : V) {ε A : ℝ}
    (hr : ‖M.ratio i j - t.val‖ ≤ ε) (hd : ‖M.deriv i j‖ ≤ A) :
    ‖M.quotient i j v - D.mult t v‖ ≤ ε*‖v‖ + (A+‖D.deriv t‖)*‖C.inclusion v‖ := by
  rw [← D.grad.norm_map,map_sub,M.leibniz,D.leibniz,add_sub_add_comm,
    ← sub_apply, ← map_sub,← sub_apply]
  have h₁ := D.bounded (M.ratio i j - t.val)
  have h₂ : ‖M.deriv i j - D.deriv t‖ ≤ A+‖D.deriv t‖ :=
    (norm_sub_le _ _).trans (add_le_add_left hd _)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((D.scalar _).le_opNorm _).trans ?_
    rw [D.grad.norm_map]
    exact mul_le_mul_of_nonneg_right (h₁.trans hr) (norm_nonneg _)
  · exact ((M.deriv i j - D.deriv t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

end Polygon.Capacity
