import Polygon.OrbitDegree
import Polygon.MarkedInverse
import Polygon.BridgeKernel
import Polygon.CapacityStripInputs
import Polygon.CornerRateCalibrated

/-! # Reduction using the actual marked slice

The homogeneous invariant coordinates, projection, extraction directions,
reference walls and survival comparison are all constructed in this
development. The spectral, geometric and stochastic inputs remain visible.
-/

noncomputable section
namespace Polygon
open Filter Topology MeasureTheory Real Set Module OrbitMark
open OrbitFactor CornerRate Erosion Clusters Capacity Hinge.Tent

variable {n : ℕ} [NeZero n] {R : Body} {Ξ : Type} [MeasurableSpace Ξ]
    {L : Law Ξ} {hn : 3 ≤ n} {hR : Regular n R} {a C : ℝ}

def sliceHeat (S : MarkedSeries hn hR) (hf : S.FullExpansion)
    (ha : 0 < a) (ha' : 0.30 < a^2)
    (hs : ∀ᶠ x in 𝓝 (0 : space n), Nonempty (Straight L hn hR x a C)) :
    MarkedHeat hn R (Dihedral.selected hn) L :=
  S.marked (Dihedral.invariants hn) (Classical.choice (S.arcs (Dihedral.invariants hn) hf ha ha' hs))

theorem slice_covers (S : MarkedSeries hn hR) (hf : S.FullExpansion)
    (ha : 0 < a) (ha' : 0.30 < a^2)
    (hs : ∀ᶠ x in 𝓝 (0 : space n), Nonempty (Straight L hn hR x a C)) :
    (sliceHeat S hf ha ha' hs).Covers :=
  fun i => packets (Dihedral.invariants hn).generates (MarkedHeat.basis ↥(space n)) i

variable {Ω E V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 900000 in
theorem series_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (B : Motion L) (shape : Erosion.Geometry n R Ξ)
    (S : MarkedSeries hn hR) (hf : S.FullExpansion)
    (ha : 0 < a) (ha' : 0.30 < a^2)
    (hs : ∀ᶠ x in 𝓝 (0 : space n), Nonempty (Straight L hn hR x a C))
    (hjets : Generation (S.fullRow (Dihedral.invariants hn)) n)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (hq : Hinge.Weight q)
    (proj : PDEInputs (((sliceHeat S hf ha ha' hs).chart hR B).atlas hn hR) g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p A : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hg : ∀ j x, (g j x)^2 ≤ A*(eigen R j)^p)
    (fold : Folding R g s)
    {D : Excursion μ (Chord.slope n) E} (P : Joint D V)
    (kernel : SideKernel.Values P fold q)
    {b₀ b₁ ν η : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hν : 1 < ν) (hη : 0 < η)
    (hj : ∀ᶠ t in 𝓝[>] (0:ℝ), Hinge.Corner fold.profile b₀ b₁ ν η t) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α := by
  let H := sliceHeat S hf ha ha' hs
  have halg := slice_covers S hf ha ha' hs
  have bridge := kernel.bridge hn hR hq hc (growth_of_power hc (eigen_nonneg R) hp hA hg)
    hb₀ hb₁ hν hη hj
  constructor
  · exact canonical_finite (G := DihedralGroup n) (V := ↥(space n)) hn hR
      shape (H.chart hR B) hjets (marking hn hR)
      (MarkedHeat.basis ↥(space n)) (fun i => by
        obtain ⟨f,_,_,hf⟩ := (H.coordinates hR B).factor (halg i)
        exact ⟨f,hf⟩)
      g s q D.X proj hc hp hA hg fold bridge
  · intro α hα
    exact canonical_stability (G := DihedralGroup n) (V := ↥(space n)) hn hR
      shape (H.chart hR B) hjets (H.coordinates hR B)
      (DihedralGroup.card (n := n)) (orthogonal n) (MarkedHeat.basis ↥(space n))
      H.polynomial halg (Dihedral.invariants hn).invariant (Dihedral.invariants hn).degrees
      g s q D.X proj hc hp hA hg fold bridge hα

end Polygon
