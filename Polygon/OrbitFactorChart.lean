import Polygon.OrbitFactorArcs
import Polygon.OrbitFactorMinimal
import Polygon.OrbitFinite

/-! # Construct the marked heat chart from spectral series on vertices

A homogeneous generating family admits a sublist giving all the
invariant-coordinate data. No factorization, derivative in invariant
coordinates, or extraction weights are assumed.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Module OrbitMetric OrbitMark Filter Topology MeasureTheory Erosion

variable {n : ℕ} [NeZero n] {ι I Ξ : Type} [Fintype ι] [MeasurableSpace Ξ]
    {hn : 3 ≤ n} {R : Body} {hR : Regular n R}

omit [Fintype ι] in
theorem packets {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Group G] [Fintype G] {ρ : G →* (V →ₗ[ℝ] V)} {p : ι → V → ℝ}
    (hp : Generates ρ p) (b : Basis I ℝ (Dual ℝ V)) (a : Index G I) :
    generator ρ b a ∈ Algebra.adjoin ℝ (Set.range p) :=
  hp.2 _ (generator_poly ρ b a) (generator_inv ρ b a)

theorem reduced_invariants (p : ι → space n → ℝ)
    (hg : Generates (G:=DihedralGroup n) (V:=↥(space n)) (action n) p)
    (hi : ∀ i g x, p i (action n g x) = p i x)
    (hd : Degrees (V:=↥(space n)) p n) :
    ∃ (s : Finset ι) (A : Invariants n s), A.p = fun i : s => p i.val := by
  obtain ⟨s,hg',hi',hd',⟨J⟩⟩ := reduced_generators
    (G:=DihedralGroup n) (V:=↥(space n)) (ρ:=action n) (p:=p) hg hi hd
  exact ⟨s,⟨_,hg',hi',hd',J⟩,rfl⟩

theorem Invariants.presentation (A : Invariants n ι) :
    ∃ B : Wave.Presentation ↥(space n) (Row ι) n,
      B.project = A.projection.project ∧ B.project 1 = 0 := by
  obtain ⟨B,hB⟩ := A.projection.presentation A.generates.1 A.degrees
  exact ⟨B,hB,by rw [hB];exact A.projection.constant 1⟩

theorem MarkedSeries.chart (S : MarkedSeries hn hR) (A : Invariants n ι)
    (hf : S.FullExpansion) {L : Law Ξ} {a C : ℝ} (ha : 0 < a) (ha' : 0.30 < a^2)
    (hs : ∀ᶠ x in 𝓝 (0 : space n), Nonempty (Straight L hn hR x a C)) :
    ∃ D : MarkedHeat hn R ι L, D.p = A.p ∧ D.A = S.partialRow A ∧ D.a = S.fullRow A ∧
      ∀ H t, 0 < t → AnalyticAt ℝ (D.F H t) 0 := by
  obtain ⟨arcs⟩ := S.arcs A hf ha ha' hs
  exact ⟨S.marked A arcs,rfl,rfl,rfl,fun H t ht =>
    ((S.analytic_factor A H t).choose_spec ht).1⟩

end OrbitFactor
end Polygon
