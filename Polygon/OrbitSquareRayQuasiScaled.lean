import Polygon.OrbitSquareRayQuasi

/-! The scalar normalization used for a perturbation whose effective
matrix enters at order two. A common centering term cancels out. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology
open scoped RealInnerProductSpace
variable {K : Mat}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : E →L[ℝ] F} {f : Fin 2 → E}
  {Q : Fin 2 → (E →L[ℝ] ℝ)}

/-- The weak equations give the fourth-order coefficient of the squared
half-gap. The centering term may itself depend on the scale. -/
theorem quasi_weighted_limit {M : ℝ → Mat} {v : ℝ → Fin 2 → E}
    {μ : ℝ → Fin 2 → ℝ} {c : ℝ → ℝ}
    (hf : ∀ i j, ⟪I (f i), I (f j)⟫ = if i = j then (1:ℝ) else 0)
    (hv : ∀ j, Tendsto (fun t => v t j - ∑ i, ⟪I (f i), I (v t j)⟫ • f i) (𝓝[≠] (0:ℝ)) (𝓝 0))
    (hg : ∀ i j, Tendsto (fun t => ⟪I (v t i), I (v t j)⟫) (𝓝[≠] (0:ℝ))
      (𝓝 (if i = j then (1:ℝ) else 0)))
    (hK : K.IsSymm) (hk : ∀ i j, K i j = Q i (f j))
    (hm : ∀ i j, Tendsto (fun t => M t i j - ⟪I (f i), I (v t j)⟫) (𝓝[≠] (0:ℝ)) (𝓝 0))
    (hr : ∀ i j, Tendsto (fun t => M t i j * ((μ t j - c t)/t^2) - Q i (v t j))
      (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => splitting (μ t 0) (μ t 1) / t^4) (𝓝[≠] (0:ℝ)) (𝓝 (value K)) := by
  apply (quasi_limit (d := fun t j => (μ t j - c t)/t^2) hf hv hg hK hk hm hr).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [splitting]
  field_simp
  ring

end Polygon.Square.MatrixSplit
