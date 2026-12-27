import Polygon.CapacityRatios
import Polygon.CapacityRatioExtend

/-! Only the values on the moving scalar support have to be controlled
for convergence. Outside that support the extension is built by
clipping a real Lipschitz extension to a shrinking tube. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter MeasureTheory Set Topology
open scoped NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} [CompactSpace A.pts]

theorem restricted_ratios (F : Family A R P K) (D : Factory A)
    (f : ℕ → C(A.pts,ℝ)) (s : ℕ → Set A.pts) (g : ℕ → ℕ → A.pts → ℝ)
    (L : ℕ → ℕ → ℝ≥0) (M : ℕ → ℝ≥0) (ε : ℕ → ℕ → ℝ)
    (hf : ∀ j, LipschitzWith (M j) (f j))
    (hg : ∀ i j, LipschitzOnWith (L i j) (g i j) (s i))
    (hb : ∀ j, ∃ B : ℝ, ∀ᶠ i in atTop, (L i j : ℝ) ≤ B)
    (he : ∀ i j, 0 ≤ ε i j) (ht : ∀ j, Tendsto (fun i => ε i j) atTop (𝓝 0))
    (h : ∀ i j, ∀ x ∈ s i, dist (g i j x) (f j x) ≤ ε i j)
    (hs : ∀ i, ∀ᵐ p ∂volume, D.e p ∉ s i →
        inclusion A ((F.spaces.pair i).outerMode 0) p = 0)
    (hm : ∀ i j, ∀ᵐ p ∂volume, inclusion A ((F.spaces.pair i).outerMode j) p =
      g i j (D.e p) * inclusion A ((F.spaces.pair i).outerMode 0) p) :
    Nonempty (Ratios F D f) := by
  choose u hu hl hd using fun i j => extend_close (hg i j) (hf j) (he i j) (h i j)
  refine ⟨⟨u,fun i j => L i j + M j,hl,?_,?_,?_⟩⟩
  · intro j
    obtain ⟨B,hB⟩ := hb j
    refine ⟨B+M j,?_⟩
    filter_upwards [hB] with i hi
    rw [NNReal.coe_add]
    exact add_le_add_left hi _
  · intro i j
    filter_upwards [hs i,hm i j] with p hp hq
    rw [hq]
    by_cases h : D.e p ∈ s i
    · rw [hu i j h]
    rw [hp h,mul_zero,mul_zero]
  intro j
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [dist_eq_norm]; exact hd i j) (ht j)

end Polygon.Capacity.Dirichlet
