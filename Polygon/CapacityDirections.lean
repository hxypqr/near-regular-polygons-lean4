import Polygon.CapacityChoice
import Polygon.CapacityMinmaxLower

/-! Successive orthogonal extrema exist for every planar body, with
no hypothesis on spectral finiteness or multiplicities. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Maximal
open scoped RealInnerProductSpace

variable {K : Body} {u : ℕ → space K}

theorem directions (K : Body) : ∃ u, Chain (inclusion K) u :=
  @Maximal.select (space K) Strict.Scalar _ (Submodule.innerProductSpace (space K))
    _ _ (inclusion K) (complete K) _ (separable K) (compact K) (inclusion_injective K)
    (unit_direction K)

theorem weak_direction (h : Chain (inclusion K) u) (j : ℕ) :
    Strict.Weak K (realize K (u j)) (‖inclusion K (u j)‖^2)⁻¹ := by
  intro z hz
  obtain ⟨w,rfl⟩ := represent (A := K) (Set.Subset.refl _) hz
  have he := h.mode j w
  change ⟪u j,w⟫ = (‖inclusion K (u j)‖^2)⁻¹ * ⟪inclusion K (u j),inclusion K w⟫
  rw [he,inv_mul_cancel_left₀ (h.positive (inclusion_injective K) j).ne']

theorem total_direction (h : Chain (inclusion K) u) (z : Strict.Pair) (hz : z ∈ Strict.H0 K)
    (he : ∀ j, ⟪(realize K (u j)).1,z.1⟫ = 0) : z.1 = 0 := by
  obtain ⟨w,rfl⟩ := represent (A := K) (Set.Subset.refl _) hz
  have hw : w = 0 := by
    apply @Maximal.Chain.total (space K) Strict.Scalar _ (Submodule.innerProductSpace (space K))
      _ _ (inclusion K) u (complete K) _ (separable K) h (compact K) (inclusion_injective K)
    intro j
    have hh := weak_direction h j _ hz
    rw [he j,mul_zero] at hh
    exact hh
  rw [hw,map_zero]
  rfl

end Polygon.Capacity.Dirichlet
