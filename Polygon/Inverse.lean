import Polygon.ExactLocal
import Polygon.FiniteCompact
import Polygon.Scaling
import Polygon.Strip
import Polygon.StrictMaximum
import Polygon.ErosionLimit
import Polygon.HeatSum
import Polygon.CutResponse
import Polygon.Bump

/-! Main theorem with the unsolved analytic and geometric premises exposed.
See the coverage table before interpreting this as a rigidity result. -/
noncomputable section
namespace Polygon
open MeasureTheory Real Clusters

variable {n : ℕ} {R : Body} {E V G Ω Ξ : Type} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [Group G] [Fintype G]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Equality of a finite initial spectrum suffices. The proof only uses
qualitative orbit separation. No inverse Hölder estimate is required. -/
theorem finite_identification {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    (S : SpectrumFacts) (A : ErosionInputs n R) (D : Chart n R E)
    (sep : Separated D) (cuts : D.CutLimits) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 0 < N ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < N, eigen P j = eigen K j) → Congruent P K := by
  obtain ⟨r, hr, hs⟩ := sep
  obtain ⟨u, hu, hq⟩ := D.close_uniform hr
  obtain ⟨ε,C,N,hε,_,hN,control⟩ :=
    D.global_cost S cuts (Selection.finite_compactness R) (regular_unique hn hR A) hu
  refine ⟨min ε r,N,lt_min hε hr,hN,?_⟩
  intro P K hP hp he
  obtain ⟨hk, hc⟩ := control P K hP (lt_min_iff.mp hp).1 0 le_rfl hε.le
    (fun j hj => by simp [he j hj])
  rw [mul_zero, Chart.cost] at hc
  have hl := D.loss_nonneg S K
  have hnz := norm_nonneg (D.p (D.Q K) - D.p P)
  have hz : loss D.Q K = 0 := by linarith
  have hz' : D.p (D.Q K) = D.p P := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
  obtain ⟨e, he'⟩ := hs P _ hP (D.polygon K) (lt_min_iff.mp hp).2 (hq K hk) hz'
  exact ⟨e, he'.trans (S.strict (D.encloses K) (sub_eq_zero.mp hz).symm)⟩

/-- Conditional finite determination for arbitrary convex competitors. -/
theorem finite_inverse_problem
    (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ)
    (D : Atlas n R E) (hjets : Generation D.a n)
    (ρ : G →* (V →ₗ[ℝ] V)) (slice : Orbit.Slice ρ D)
    (complete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (J : ℝ → ℝ → ℝ) (X : Ω → ℝ)
    (limits : BoundaryLimits D g (HingeCut s q))
    (growth : Growth (eigen R) g)
    (bridge : Hinge.Bridge ν X q J)
    (profile : SideProfile (eigen R) g s J) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 0 < N ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < N, eigen P j = eigen K j) → Congruent P K := by
  let erosion := shape.coefficients
  let C := D.chart hjets
  have hsep := Orbit.separates ρ (D := C) slice
  have hc := shift_data_of_hinge_cuts C limits growth (eigen_nonneg R) (fun _ h => heat_summable R h) bridge profile
  have S := variationalFacts Trials.exists_admissible strict_unconditional
  have cuts := cut_limits_of_shifts C S complete
    (fun _ h => Selection.spectral_continuity scaled_inclusion h) hc
  exact finite_identification hn hR S erosion C hsep cuts

/-- A reduction of Theorem 1.1 with no proximity hypothesis on K.
The eigenvalues in the conclusion are variational Dirichlet eigenvalues.
The existence of the atlas, the microlocal input and the cut/erosion
data are not proved by this theorem. -/
theorem inverse_problem
    (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ)
    (D : Atlas n R E) (hjets : Generation D.a n)
    (ρ : G →* (V →ₗ[ℝ] V)) (slice : Orbit.Slice ρ D)
    (complete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (J : ℝ → ℝ → ℝ) (X : Ω → ℝ)
    (limits : BoundaryLimits D g (HingeCut s q))
    (growth : Growth (eigen R) g)
    (bridge : Hinge.Bridge ν X q J)
    (profile : SideProfile (eigen R) g s J) :
    ∃ ε > 0, ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j, eigen P j = eigen K j) → ∃ e : Plane ≃ᵢ Plane, e '' P.pts = K.pts := by
  obtain ⟨ε,N,hε,_,hf⟩ :=
    finite_inverse_problem hn hR shape D hjets ρ slice complete g s q J X limits growth bridge profile
  exact ⟨ε,hε,fun P K hp hr he => hf P K hp hr (fun j _ => he j)⟩

end Polygon
