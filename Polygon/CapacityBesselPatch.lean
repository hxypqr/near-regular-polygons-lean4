import Polygon.CapacityBesselSector

/-! Sector patches and boundary values stated using only the original
polar solutions, their outer traces and the two coordinate curves. -/

noncomputable section
namespace Polygon.Capacity.Dirichlet
open Real Filter Set Expansion
open scoped NNReal Topology

def BesselPatch (u w : Plane → ℝ) (p : Plane) (ρ δ : ℝ) (L : ℝ≥0) : Prop :=
  ∃ (S T : BesselSector) (r θ : ℝ) (v : Plane) (x y : ℝ → Plane),
    (∀ t ∈ Icc 0 π, |S.trace t| ≤ L*π) ∧ Arc.PositiveArc T.trace δ L ∧
    0 < r ∧ r < ρ/2 ∧ modulus ρ (3*(L*π)) * r ≤ firstBound δ L / 2 ∧ S.ν = T.ν ∧
    0 < θ ∧ θ < π/T.ν ∧ x r = p ∧ y θ = p ∧ ‖v‖ = 1 ∧
    HasDerivAt x v r ∧ HasDerivAt y (r • Side.turn v) θ ∧
    (∀ᶠ t in 𝓝 r, u (x t) = S.solution ρ t θ ∧ w (x t) = T.solution ρ t θ) ∧
    (∀ᶠ t in 𝓝 θ, u (y t) = S.solution ρ r t ∧ w (y t) = T.solution ρ r t)

theorem BesselPatch.sector {u w : Plane → ℝ} {p : Plane} {ρ δ : ℝ} {L : ℝ≥0}
    (h : BesselPatch u w p ρ δ L) : SectorPatch u w p ρ δ L := by
  obtain ⟨S,T,r,θ,v,x,y,hS,hT,hr,hs,hm,hν,hθ,ht,hx,hy,hv,hx',hy',ha,hb⟩ := h
  have hρ : 0 < ρ := by linarith
  have hθS : θ ∈ Ioo 0 (π/S.ν) := ⟨hθ,by rw [hν]; exact ht⟩
  have hθT : θ ∈ Ioo 0 (π/T.ν) := ⟨hθ,ht⟩
  have hi : r ∈ Ioo 0 (ρ/2) := ⟨hr,hs⟩
  refine ⟨S.expansion,T.expansion,r,θ,v,x,y,S.bounded hS,T.ground hT,hr,hs,
    hm,hν,hθ,ht,hx,hy,hv,hx',hy',?_,?_⟩
  · filter_upwards [ha,S.radial_eq hρ hi hθS,T.radial_eq hρ hi hθT] with t h h₁ h₂
    exact ⟨h.1.trans h₁,h.2.trans h₂⟩
  · filter_upwards [hb,S.angle_eq hρ hi hθS,T.angle_eq hρ hi hθT] with t h h₁ h₂
    exact ⟨h.1.trans h₁,h.2.trans h₂⟩

def leading (T : BesselSector) := Arc.coeff T.trace 0 / Bessel.F T.ν T.τ

lemma leading_eq (T : BesselSector) : leading T = T.expansion.coeff 1 := by
  change leading T = T.toBesselTrace.coefficient (0+1)
  simp [leading, BesselTrace.coefficient]

def BesselValue (R : Body) (p : Plane) (u w : Plane → ℝ) (b : ℝ) : Prop :=
  ∃ z : ℝ → Plane, Tendsto z (𝓝[>] 0) (𝓝 p) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ interior R.pts) ∧
    ((∃ a c : ℝ, c ≠ 0 ∧ b = a/c ∧ u (z 0) = 0 ∧ w (z 0) = 0 ∧
      HasDerivWithinAt (u ∘ z) a (Ioi 0) 0 ∧ HasDerivWithinAt (w ∘ z) c (Ioi 0) 0) ∨
    (∃ (S T : BesselSector) (ρ δ θ : ℝ) (L : ℝ≥0), 0 < ρ ∧ 0 < δ ∧
      (∀ t ∈ Icc 0 π, |S.trace t| ≤ L*π) ∧ Arc.PositiveArc T.trace δ L ∧
      S.ν = T.ν ∧ 0 < θ ∧ θ < π/T.ν ∧ b = leading S / leading T ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), u (z t) = S.solution ρ t θ) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), w (z t) = T.solution ρ t θ)))

theorem BesselValue.boundary {R : Body} {p : Plane} {u w : Plane → ℝ} {b : ℝ}
    (h : BesselValue R p u w b) : BoundaryValue R p u w b := by
  obtain ⟨z,hz,hi,h⟩ := h
  refine ⟨z,hz,hi,h.imp_right ?_⟩
  rintro ⟨S,T,ρ,δ,θ,L,hρ,hδ,hS,hT,hν,hθ,ht,hb,hu,hw⟩
  rw [leading_eq,leading_eq] at hb
  refine ⟨S.expansion,T.expansion,ρ,δ,θ,L,hρ,hδ,S.bounded hS,T.ground hT,hν,hθ,ht,hb,?_,?_⟩
  · filter_upwards [hu,Ioo_mem_nhdsGT (half_pos hρ)] with t h ht'
    exact h.trans (S.solution_eq hρ ht' ⟨hθ,by rw [hν]; exact ht⟩)
  · filter_upwards [hw,Ioo_mem_nhdsGT (half_pos hρ)] with t h ht'
    exact h.trans (T.solution_eq hρ ht' ⟨hθ,ht⟩)

end Polygon.Capacity.Dirichlet
