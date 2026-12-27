import Polygon.OrbitFinite
import Polygon.OrbitSpectral

/-! # Finite algebraic input for the spectral reductions

For exact determination, recover the explicit packet list by arbitrary
functions of atlas coordinates. For quantitative stability, express that
same finite list by polynomials in the proposed generators of degree at
most n. This keeps the order bound 2n for the test and n for the
homogeneous generator list separate.
-/

noncomputable section
namespace Polygon
open MeasureTheory Clusters Capacity Module

variable {n : ℕ} {R : Body} {E V G ι I Ω Ξ : Type} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [Fintype G] [Fintype I]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ρ : G →* (V →ₗ[ℝ] V)} {D : Atlas n R E}

namespace Orbit.Marking

variable (A : Marking n R ρ) (b : Basis I ℝ (Dual ℝ V))

def Observes (D : Atlas n R E) : Prop :=
  ∀ a : OrbitMetric.Index G I, ∃ q : E → ℝ, ∀ P, NGon n P → gap P R < A.r →
    OrbitMetric.generator ρ b a (A.mark P) = q (D.p P)

def packetSlice (h : A.Observes b D) : Slice ρ D where
  r := A.r
  pos := A.pos
  mark := A.mark
  isometry := fun _ _ hP hQ hp hq g => A.congruent hP hQ hp hq g
  invariants := by
    intro F hF hi
    have hf := (OrbitMetric.finite_generators ρ b).2 F hF hi
    clear hF hi
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨a,rfl⟩ := hf
      exact h a
    | algebraMap r => exact ⟨fun _ => r,fun _ _ _ => rfl⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨u,hu⟩ := jh
      exact ⟨q+u,fun P hp hr => congrArg₂ (·+·) (hq _ hp hr) (hu _ hp hr)⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨u,hu⟩ := jh
      exact ⟨q*u,fun P hp hr => congrArg₂ (·*·) (hq _ hp hr) (hu _ hp hr)⟩

end Orbit.Marking

variable [FiniteDimensional ℝ E]
theorem finite_from_packets (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : Atlas n R E) (hjets : Generation D.a n)
    (A : Orbit.Marking n R ρ) (b : Basis I ℝ (Dual ℝ V)) (hp : A.Observes b D)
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
  finite_from_capacity hn hR shape D hjets ρ (A.packetSlice b hp) complete g s q X
    hsimple proj hc hp' hC hg fold bridge

theorem stability_from_packets [Fintype ι]
    (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : Atlas n R E) (hjets : Generation D.a n)
    (A : Orbit.Coordinates ρ D ι) (hcard : Fintype.card G = 2*n)
    (ho : OrbitMetric.Orthogonal ρ) (b : Basis I ℝ (Dual ℝ V))
    (hp : ∀ i, A.p i ∈ OrbitMetric.polys V)
    (ht : ∀ a : OrbitMetric.Index G I,
      OrbitMetric.generator ρ b a ∈ Algebra.adjoin ℝ (Set.range A.p))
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
  obtain ⟨B⟩ := A.estimate hcard ho (OrbitMetric.generates_of_packets ρ b hp ht) hi hd
  exact stability_from_sectors hn hR shape D hjets complete g s q X hsimple proj hc hp' hC
    hg fold bridge B sectors ha

end Polygon
