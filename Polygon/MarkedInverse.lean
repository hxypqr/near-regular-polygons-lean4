import Polygon.MarkedHeat
import Polygon.CapacityCuts

/-! Specialization to the dihedral representation on the centered slice. -/
noncomputable section
namespace Polygon
open Filter Topology Real MeasureTheory Set Module OrbitMark
open CornerRate Erosion Clusters Capacity

variable {n : ℕ} [NeZero n] {R : Body} {ι Ξ Ω : Type} [Fintype ι] [MeasurableSpace Ξ]
  [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {L : Law Ξ}

/-- Inputs in the convex-body part. Two constraints on the regular reference
are deduced from the actual regular geometry. -/
structure ConvexData (n : ℕ) (R : Body) (L : Law Ξ) where
  normals : ∀ P, NormalData P
  bounds : ∀ P, Bounds L P
  expected : ∀ P, (∫ ω, (bounds P).outer ω ∂L.μ) = (normals P).B
  reference : (normals R).B = (2*π/12)*(Angles.target n+1)
  mean : (∫ ω, volume.real (CornerRate.outer n (L.path ω)) ∂L.μ) = (normals R).B

def ConvexData.geometry (D : ConvexData n R L) (hn : 3 ≤ n) (hR : Regular n R)
    (B : Motion L) : Erosion.Geometry n R Ξ :=
  geometry_of_mean hn hR L D.normals D.bounds D.expected D.reference
    (Eventually.of_forall fun ω => by
      rw [B.bridge]
      exact isCompact_range (pin (B.W ω)).continuous) D.mean

namespace MarkedHeat
variable {hn : 3 ≤ n} (D : MarkedHeat hn R ι L)

def basis (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :=
  Module.finBasis ℝ (Module.Dual ℝ V)

def Covers : Prop :=
  ∀ a, OrbitMetric.generator (V := ↥(space n)) (G := DihedralGroup n)
    (action n) (basis ↥(space n)) a ∈ Algebra.adjoin ℝ (Set.range D.p)

end MarkedHeat

theorem marked_finite (hn : 3 ≤ n) (hR : Regular n R)
    (B : Motion L) (shape : ConvexData n R L) (D : MarkedHeat hn R ι L)
    (hjets : Generation D.a n) (halg : D.Covers)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (proj : PDEInputs ((D.chart hR B).atlas hn hR) g (ConvexCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s)
    (bridge : Hinge.Bridge ν X q fold.profile) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 0 < N ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < N, eigen P j = eigen K j) → Congruent P K :=
  canonical_finite (G := DihedralGroup n) (V := ↥(space n)) hn hR
    (shape.geometry hn hR B) (D.chart hR B) hjets (marking hn hR)
    (MarkedHeat.basis ↥(space n)) (fun a => by
      obtain ⟨f,_,_,hf⟩ := (D.coordinates hR B).factor (halg a)
      exact ⟨f,hf⟩)
    g s q X (proj.hinge bridge.1.cont) hc hp hC hg fold bridge

theorem marked_stability (hn : 3 ≤ n) (hR : Regular n R)
    (B : Motion L) (shape : ConvexData n R L) (D : MarkedHeat hn R ι L)
    (hjets : Generation D.a n) (halg : D.Covers)
    (hi : ∀ i g z, D.p i (action n g z) = D.p i z)
    (hd : OrbitMetric.Degrees (V := ↥(space n)) D.p n)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (proj : PDEInputs ((D.chart hR B).atlas hn hR) g (ConvexCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s) (bridge : Hinge.Bridge ν X q fold.profile)
    {α : ℝ} (ha : Exponent n α) : Stability n R α :=
  canonical_stability (G := DihedralGroup n) (V := ↥(space n)) hn hR
    (shape.geometry hn hR B) (D.chart hR B) hjets (D.coordinates hR B)
    (DihedralGroup.card (n := n)) (orthogonal n) (MarkedHeat.basis ↥(space n)) D.polynomial halg hi hd
    g s q X (proj.hinge bridge.1.cont) hc hp hC hg fold bridge ha

end Polygon
