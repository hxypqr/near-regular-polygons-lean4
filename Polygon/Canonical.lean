import Polygon.Simplicity
import Polygon.GapCut
import Polygon.Arclength
import Polygon.OrbitPacketSlice
import Polygon.CapacitySectorData

/-! The near-regular spectral reductions with a fixed geometric envelope
and a canonical family of whole-cluster truncations. -/
noncomputable section
namespace Polygon
open MeasureTheory Filter Topology Real Clusters Capacity Module

/-- Data for the heat chart only. The cutoff indexed by H is in a
uniform spectral gap, and includes every eigenvalue below that gap. -/
structure HeatChart (n : ℕ) (R : Body) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : Body → E
  center : ∀ {P}, (∀ i, NGon n (P i)) → Approaches P R →
    Tendsto (fun i => p (P i)) atTop (𝓝 0)
  F : ℕ → ℝ → E → ℝ
  A : ℕ → ℝ → E →L[ℝ] ℝ
  a : ℝ → E →L[ℝ] ℝ
  factor : ∀ H t, 0 < t → ∃ r > 0, ∀ P, NGon n P → gap P R < r →
    firstHeat P t (gapCutoff R H) = F H t (p P)
  smooth : ∀ H t, 0 < t → HasStrictFDerivAt (F H t) (A H t) 0
  jetLimit : ∀ t, 0 < t → ∀ v, Tendsto (fun H => A H t v) atTop (𝓝 (a t v))
  arcs : ∀ v, ShapeRate.Realization (fun t => a t v)

variable {n : ℕ} {R : Body} {E V G ι I Ω Ξ : Type} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def HeatChart.atlas (D : HeatChart n R E) (hn : 3 ≤ n) (hR : Regular n R) :
    Atlas n R E := by
  letI : NeZero n := ⟨by omega⟩
  exact ⟨D.p, Contact.Q hn hR, Contact.Q_polygon hn hR, Contact.Q_encloses hn hR,
    Contact.Q_close hn hR, D.center, gapCutoff R, gapCutoff_cofinal R, D.F, D.A, D.a,
    D.factor, D.smooth, D.jetLimit, D.arcs⟩

theorem HeatChart.whole (D : HeatChart n R E) (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ H, ∃ r : ℝ, ∀ j, j < (D.atlas hn hR).m H ↔ eigen R j ≤ r :=
  fun H => ⟨gapHeight R H,gapCutoff_iff R H⟩

variable [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [Fintype G] [Fintype I]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ρ : G →* (V →ₗ[ℝ] V)}

theorem canonical_finite (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : HeatChart n R E) (hjets : Generation D.a n)
    (A : Orbit.Marking n R ρ) (b : Basis I ℝ (Dual ℝ V)) (hp : A.Observes b (D.atlas hn hR))
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (proj : PDEInputs (D.atlas hn hR) g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp' : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s)
    (bridge : Hinge.Bridge ν X q fold.profile) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 0 < N ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < N, eigen P j = eigen K j) → Congruent P K :=
  finite_from_packets hn hR shape (D.atlas hn hR) hjets A b hp (D.whole hn hR)
    g s q X (first_gap R) proj.rotated hc hp' hC hg fold bridge

theorem canonical_stability [Fintype ι]
    (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : HeatChart n R E) (hjets : Generation D.a n)
    (A : Orbit.Coordinates ρ (D.atlas hn hR) ι) (hcard : Fintype.card G = 2*n)
    (ho : OrbitMetric.Orthogonal ρ) (b : Basis I ℝ (Dual ℝ V))
    (hp : ∀ i, A.p i ∈ OrbitMetric.polys V)
    (ht : ∀ a : OrbitMetric.Index G I,
      OrbitMetric.generator ρ b a ∈ Algebra.adjoin ℝ (Set.range A.p))
    (hi : ∀ i g z, A.p i (ρ g z) = A.p i z) (hd : OrbitMetric.Degrees A.p n)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (proj : PDEInputs (D.atlas hn hR) g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp' : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s) (bridge : Hinge.Bridge ν X q fold.profile)
    {α : ℝ} (ha : Exponent n α) : Stability n R α :=
  stability_from_packets hn hR shape (D.atlas hn hR) hjets A hcard ho b hp ht hi hd
    (D.whole hn hR) g s q X (first_gap R) proj.rotated hc hp' hC hg fold bridge (proj.sectorData hn) ha

end Polygon
