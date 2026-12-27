import Polygon.OrbitGenerators
import Polygon.SectorUniform

/-! # Finite spectral stability from a marked vertex model

This route supplies the polynomial slice and the polygon comparison
directly. The domain projection, heat and sector data have the same
meaning as in the spectral reductions.
-/

noncomputable section
namespace Polygon
open MeasureTheory Clusters Capacity

variable {n : ℕ} {R : Body} {E V G ι Ω Ξ : Type} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group G] [Fintype G]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ρ : G →* (V →ₗ[ℝ] V)} {D : Atlas n R E}

omit [FiniteDimensional ℝ E] in
theorem Orbit.Coordinates.estimate [FiniteDimensional ℝ V] [Fintype ι]
    (A : Orbit.Coordinates ρ D ι) (hcard : Fintype.card G = 2*n)
    (ho : OrbitMetric.Orthogonal ρ) (hp : OrbitMetric.Generates ρ A.p)
    (hi : ∀ i g z, A.p i (ρ g z) = A.p i z) (hd : OrbitMetric.Degrees A.p n) :
    Nonempty (PolygonEstimate D) := by
  obtain ⟨r,C,hr,hC,h⟩ := A.comparison hcard ho hp hi hd
  exact ⟨⟨r,C,hr,hC,h⟩⟩

theorem finite_from_vertices (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : Atlas n R E) (hjets : Generation D.a n)
    (A : Orbit.Coordinates ρ D ι) (hp : OrbitMetric.Generates ρ A.p)
    (complete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (hsimple : eigen R 0 < eigen R 1)
    (proj : RotatedInputs D g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp' : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s)
    (bridge : Hinge.Bridge ν X q fold.profile) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 0 < N ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < N, eigen P j = eigen K j) → Congruent P K :=
  finite_from_capacity hn hR shape D hjets ρ (A.slice hp) complete g s q X
    hsimple proj hc hp' hC hg fold bridge

theorem stability_from_vertices [FiniteDimensional ℝ V] [Fintype ι]
    (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : Atlas n R E) (hjets : Generation D.a n)
    (A : Orbit.Coordinates ρ D ι) (hcard : Fintype.card G = 2*n)
    (ho : OrbitMetric.Orthogonal ρ) (hp : OrbitMetric.Generates ρ A.p)
    (hi : ∀ i g z, A.p i (ρ g z) = A.p i z) (hd : OrbitMetric.Degrees A.p n)
    (complete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (hsimple : eigen R 0 < eigen R 1)
    (proj : RotatedInputs D g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp' : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s) (bridge : Hinge.Bridge ν X q fold.profile)
    (sectors : ∀ α : ℝ, 0 < α → α < ((n:ℝ)-2)/(2*n) → SectorData D (1/α))
    {α : ℝ} (ha : Exponent n α) : Stability n R α := by
  obtain ⟨B⟩ := A.estimate hcard ho hp hi hd
  exact stability_from_sectors hn hR shape D hjets complete g s q X hsimple proj hc hp' hC
    hg fold bridge B sectors ha

end Polygon
