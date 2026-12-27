import Polygon.OrbitSquareRayMatrixGram

/-! Entrywise formulations for weak equations and rescaled eigenvalues. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology Matrix
variable {α : Type*} {l : Filter α} {M J : α → Mat} {u v : α → ℝ} {K : Mat}

theorem column_limit {d : α → Fin 2 → ℝ} (hK : K.IsSymm)
    (hg : ∀ i j : Fin 2, Tendsto
      (fun t => ∑ k : Fin 2, M t k i * M t k j) l (𝓝 (if i = j then (1:ℝ) else 0)))
    (hr : ∀ i j : Fin 2, Tendsto
      (fun t => (∑ k : Fin 2, K i k * M t k j) - M t i j * d t j) l (𝓝 0)) :
    Tendsto (fun t => ((d t 0 - d t 1)/2)^2) l (𝓝 (value K)) := by
  refine residual_limit (M := M) hK ?_ ?_
  · intro i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hg i j
  · intro i j
    have hv (t : α) : ![d t 0, d t 1] = d t := by funext k; fin_cases k <;> rfl
    simp only [diagPair, hv, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.zero_apply]
    simpa only [Matrix.mul_apply] using hr i j

theorem weighted_limit {M : ℝ → Mat} {r s : ℝ → ℝ} {Λ : ℝ} (hK : K.IsSymm)
    (hg : Entries (𝓝[≠] (0:ℝ)) (fun t => (M t)ᵀ * M t) 1)
    (hr : Entries (𝓝[≠] (0:ℝ)) (fun t => K * M t - M t *
      diagPair ((r t - Λ)/t^2) ((s t - Λ)/t^2)) 0) :
    Tendsto (fun t => splitting (r t) (s t) / t^4) (𝓝[≠] (0:ℝ)) (𝓝 (value K)) := by
  apply (residual_limit (u := fun t => (r t - Λ)/t^2) (v := fun t => (s t - Λ)/t^2)
    hK hg hr).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [splitting]
  field_simp
  ring

end Polygon.Square.MatrixSplit
