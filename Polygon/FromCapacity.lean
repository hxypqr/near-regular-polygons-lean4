import Polygon.CapacityRotation
import Polygon.Inverse

/-! Passing from the variational projection data to finite determination.
Complete eigenspace sums also remove the choice of orthonormal bases when
folding the boundary down to a half-side. -/
noncomputable section
namespace Polygon
open MeasureTheory Filter Topology Real Clusters Capacity

variable {n : ℕ} {R : Body} {E V G Ω Ξ : Type} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [Group G] [Fintype G]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

lemma level_indices {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (Λ : Set.range z) :
    ∃ I : Finset ℕ, ∀ j, j ∈ I ↔ z j = Λ.val := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hz.eventually_gt_atTop Λ.val)
  refine ⟨(Finset.range N).filter (fun j => z j = Λ.val),fun j => ?_⟩
  rw [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
  exact fun he => lt_of_not_ge fun hj => (hN j hj).ne he.symm

/-- The folding map presents each boundary point by a representative on
a half-side. The isometry may depend on the point and the cluster. -/
structure Folding (R : Body) (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ) where
  γ : ℝ → Boundary R
  range : ∀ x, s x ∈ Set.Icc (0:ℝ) (1/2)
  cont : ContinuousOn γ (Set.Icc 0 (1/2))
  right : ∀ a ∈ Set.Icc (0:ℝ) (1/2), s (γ a) = a
  symmetry : ∀ x, ∀ (Λ : Set.range (eigen R)) (I : Finset ℕ),
    (∀ j, j ∈ I ↔ eigen R j = Λ.val) →
    ∃ U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I,
      vector I g (γ (s x)) = U (vector I g x)

namespace Folding
variable {g : ℕ → Boundary R → ℝ} {s : Boundary R → ℝ} (F : Folding R g s)

def profile (t r : ℝ) := boundaryProfile (eigen R) g t (F.γ r)

theorem side (hg : Growth (eigen R) g) (hc : ∀ j, Continuous (g j)) :
    SideProfile (eigen R) g s F.profile := by
  have hz := eigen_diverges R
  apply hg.sideProfile hc (eigen_nonneg R) (fun _ h => heat_summable R h) F.range F.γ F.cont F.right
  intro t ht x
  have he : levelWeight (eigen R) g (Measure.dirac x) =
      levelWeight (eigen R) g (Measure.dirac (F.γ (s x))) := by
    funext Λ
    obtain ⟨I,hI⟩ := level_indices hz Λ
    obtain ⟨U,hU⟩ := F.symmetry x Λ I hI
    rw [hg.levelWeight_eq _ Λ I hI,hg.levelWeight_eq _ Λ I hI, integral_dirac,integral_dirac,
      ← vector_norm,← vector_norm,hU,U.norm_map]
  have hu (y : Boundary R) := hg.response_hasSum (eigen_nonneg R) (Measure.dirac y) ht
    (heat_summable R (half_pos ht))
  have h := hu x
  rw [he,integral_dirac] at h
  simpa only [profile,integral_dirac] using h.unique (hu (F.γ (s x)))

end Folding

/-- A finite-spectrum reduction using the projection method for moving
domains. The hypotheses here contain no formula for eigenvalue shifts
and allow a varying orthonormal basis within each multiple eigenspace. -/
theorem finite_from_capacity (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : Atlas n R E) (hjets : Generation D.a n)
    (ρ : G →* (V →ₗ[ℝ] V)) (slice : Orbit.Slice ρ D)
    (complete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (hsimple : eigen R 0 < eigen R 1)
    (proj : RotatedInputs D g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s)
    (bridge : Hinge.Bridge ν X q fold.profile) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 0 < N ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < N, eigen P j = eigen K j) → Congruent P K := by
  have growth := growth_of_power hc (eigen_nonneg R) hp hC hg
  have limits := boundary_limits_rotated proj growth
    (fun h => Selection.spectral_continuity scaled_inclusion h) hsimple
  exact finite_inverse_problem hn hR shape D hjets ρ slice complete g s q fold.profile X
    limits growth bridge (fold.side growth hc)

end Polygon
