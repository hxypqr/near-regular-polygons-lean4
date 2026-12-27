import Polygon.OrbitSquareRayQuasiForm
import Polygon.OrbitSquareProjection

/-! Applying the abstract reduction to a selected sine pair. -/

noncomputable section
namespace Polygon.Square.System
open Filter Topology MatrixSplit
open scoped RealInnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : E →L[ℝ] F} {R : Body} {H : HilbertBasis ℕ ℝ E}
  [CompleteSpace E] (D : System R H I)
  {v : ℝ → Fin 2 → E} {μ : ℝ → Fin 2 → ℝ}
  {w : Fin 2 → E} {K : Mat} {m n : ℕ}
  {L Q : E →L[ℝ] E →L[ℝ] ℝ} {A M : ℝ → E → E → ℝ}
  {C B : ℝ}

/-- The order of the reference modes is (m,n) followed by (n,m). -/
theorem quasi_selected_limit (hs : Selected m n)
    (hC : 0 ≤ C)
    (ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |A t u z - (⟪u,z⟫ - (Frequency m n) * ⟪I u,I z⟫ + t * L u z + t^2 * Q u z)| ≤
        C * |t|^3 * ‖u‖ * ‖z‖)
    (hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |M t u z - ⟪I u,I z⟫| ≤ C * |t| * ‖u‖ * ‖z‖)
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ‖v t i‖ ≤ B)
    (ho : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i j,
      M t (v t i) (v t j) = if i = j then (1:ℝ) else 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i u, A t u (v t i) = (μ t i - (Frequency m n)) * M t u (v t i))
    (hμ : ∀ i, Tendsto (fun t => μ t i) (𝓝[≠] (0:ℝ)) (𝓝 (Frequency m n)))
    (hw : ∀ i u, ⟪w i,u⟫ - (Frequency m n) * ⟪I (w i),I u⟫ = -L (![D.mode m n, D.mode n m] i) u)
    (hK : K.IsSymm)
    (hk : ∀ i j, K i j = (Q (![D.mode m n, D.mode n m] i) + L (w i)) (![D.mode m n, D.mode n m] j)) :
    Tendsto (fun t => splitting (μ t 0) (μ t 1) / t^4) (𝓝[≠] (0:ℝ)) (𝓝 (value K)) := by
  refine quasi_form_limit (f := ![D.mode m n, D.mode n m])
    (P := 1 + Square.energy m n) hC ha hm hb ho he hμ ?_ ?_ ?_ hw hK hk
  · intro z
    rw [Fin.sum_univ_two]
    exact D.complement_bound hs z
  · obtain ⟨hm',hn',hne⟩ := hs.positive
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪I (D.mode m n),I (D.mode m n)⟫ = 1
      rw [D.ortho hm' hn' hm' hn', if_pos ⟨rfl,rfl⟩]
    · change ⟪I (D.mode m n),I (D.mode n m)⟫ = 0
      rw [D.ortho hm' hn' hn' hm', if_neg (fun h => hne h.1)]
    · change ⟪I (D.mode n m),I (D.mode m n)⟫ = 0
      rw [D.ortho hn' hm' hm' hn', if_neg (fun h => hne h.2)]
    · change ⟪I (D.mode n m),I (D.mode n m)⟫ = 1
      rw [D.ortho hn' hm' hn' hm', if_pos ⟨rfl,rfl⟩]
  · intro i u
    fin_cases i
    · exact D.weak m n u
    · rw [← freq_swap m n]
      exact D.weak n m u

end Polygon.Square.System
