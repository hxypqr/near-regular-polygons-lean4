import Polygon.OrbitDegreeFinite
import Polygon.OrbitFactorChart
import Polygon.OrbitMarkFixed

/-! # Homogeneous minimal generators on the actual polygon slice

The sole representation-theoretic hypothesis of the degree bound is
verified by the cyclic fixed line calculation on the marked vertex
space. The canonical heat chart now takes only analytic and geometric
inputs.
-/

noncomputable section
namespace Polygon
namespace Dihedral
open Module OrbitMetric OrbitFactor OrbitMark Filter Topology MeasureTheory Erosion

variable {n : ℕ} [NeZero n]

theorem slice_fixed (hn : 3 ≤ n) :
    Fixed (n:=n) (V:=↥(space n)) (action n) :=
  fun x hx => cyclic_fixed_all hn x hx _

abbrev SliceIndex (n : ℕ) :=
  LowIndex n (Fin (finrank ℝ (Dual ℝ ↥(space n))))

set_option maxHeartbeats 800000 in
theorem slice_generators (hn : 3 ≤ n) :
    ∃ (s : Finset (SliceIndex n)), Nonempty (Invariants n s) := by
  obtain ⟨s,hg,hi,hd,⟨J⟩⟩ := minimal_generation
    (n:=n) (V:=↥(space n)) (action n) (Module.finBasis ℝ _) (slice_fixed hn)
  exact ⟨s,⟨⟨_,hg,hi,hd,J⟩⟩⟩

def selected (hn : 3 ≤ n) := (slice_generators hn).choose

def invariants (hn : 3 ≤ n) : Invariants n (selected hn) :=
  Classical.choice (slice_generators hn).choose_spec

variable {Ξ : Type} [MeasurableSpace Ξ] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

theorem heat_chart (S : MarkedSeries hn hR)
    (hf : S.FullExpansion) {L : Law Ξ} {a C : ℝ} (ha : 0 < a) (ha' : 0.30 < a^2)
    (hs : ∀ᶠ x in 𝓝 (0 : space n), Nonempty (Straight L hn hR x a C)) :
    ∃ D : MarkedHeat hn R (selected hn) L,
      D.p = (invariants hn).p ∧ D.A = S.partialRow (invariants hn) ∧
      D.a = S.fullRow (invariants hn) ∧ ∀ H t, 0 < t → AnalyticAt ℝ (D.F H t) 0 :=
  S.chart (invariants hn) hf ha ha' hs

end Dihedral
end Polygon
