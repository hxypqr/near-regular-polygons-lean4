import Polygon.CapacitySectorPatch
import Polygon.CapacityTraceAlong

/-! Limiting boundary coefficients come from normal derivatives
on open sides and the leading Bessel coefficients at vertices. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set Real
open scoped NNReal Topology

def BoundaryValue (R : Body) (p : Plane) (u w : Plane → ℝ) (b : ℝ) : Prop :=
  ∃ z : ℝ → Plane, Tendsto z (𝓝[>] 0) (𝓝 p) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ interior R.pts) ∧
    ((∃ a c : ℝ, c ≠ 0 ∧ b = a/c ∧ u (z 0) = 0 ∧ w (z 0) = 0 ∧
      HasDerivWithinAt (u ∘ z) a (Ioi 0) 0 ∧ HasDerivWithinAt (w ∘ z) c (Ioi 0) 0) ∨
    (∃ (S T : Expansion) (ρ δ θ : ℝ) (L : ℝ≥0), 0 < ρ ∧ 0 < δ ∧
      BoundedSeries S L ∧ GroundSeries T δ L ∧ S.ν = T.ν ∧ 0 < θ ∧ θ < π/T.ν ∧
      b = S.coeff 1 / T.coeff 1 ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), u (z t) = S.wave ρ t θ) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), w (z t) = T.wave ρ t θ)))

theorem BoundaryValue.along {R : Body} {p : Plane} {u w : Plane → ℝ} {b : ℝ}
    (h : BoundaryValue R p u w b) : Along R p u w b := by
  obtain ⟨z,hz,hi,h⟩ := h
  rcases h with ⟨a,c,hc,rfl,h₁,h₂,hu,hw⟩ | ⟨S,T,ρ,δ,θ,L,hρ,hδ,hS,hT,hν,hθ,hs,rfl,hu,hw⟩
  · exact Along.side hz hi hu hw h₁ h₂ hc
  obtain ⟨hb,ht⟩ := hT.bounds hδ
  exact Along.corner hz hi hu hw hν hθ hs hS.bound hb hρ ((firstBound_pos hδ L).trans_le ht)

end Polygon.Capacity.Dirichlet
