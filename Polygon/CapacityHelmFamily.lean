import Polygon.CapacityHelmLipschitz
import Polygon.CapacityCornerContinuousInputs

/-! Passage from arbitrary weak eigenfunctions to the mass-normalized
outer modes in a moving family, without assuming simple eigenvalues. -/

noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Strict
open scoped Topology NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} (F : Family A R P K)

def Family.weakMode (i j : ℕ) : Strict.Pair :=
  (inclusion A ((F.spaces.pair i).outerMode j),((F.spaces.pair i).outerMode j).val)

lemma Family.weakMode_mem (i j : ℕ) : F.weakMode i j ∈ H0 (F.outer i) := by
  let W := F.spaces.pair i
  exact (show W.outerMode j ∈ W.Q from W.Q.smul_mem _ (W.q_mem _))

lemma Family.weakMode_weak (i j : ℕ) : Weak (F.outer i) (F.weakMode i j) (eigen (P i) j) := by
  intro w hw
  have hc : IsClosed {p : Strict.Pair | inner ℝ (F.weakMode i j).2 p.2 =
      eigen (P i) j * inner ℝ (F.weakMode i j).1 p.1} := isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (show (Strict.tests (F.outer i) : Set Strict.Pair) ⊆ _ from
    fun y hy => F.outer_equation i j y hy) hc hw

lemma Family.weakMode_norm (i j : ℕ) : ‖(F.weakMode i j).1‖ = 1 := by
  let W := F.spaces.pair i
  change ‖W.embed (W.outerMode j)‖ = 1
  rw [Capacity.Pair.outerMode,map_smul,W.outer,smul_inv_smul₀ (eigen_pos (P i) j).ne',
    W.ou.norm_eq_one]

theorem Family.uniform_modes (h : Approaches P R) (j : ℕ) :
    ∃ J : ℝ≥0, ∀ k, ∃ g : Plane → ℝ, LipschitzWith J g ∧
      ⇑(F.weakMode k j).1 =ᵐ[volume] g := by
  obtain ⟨D,hD⟩ := (Selection.spectral_continuity scaled_inclusion h j).bddAbove_range
  obtain ⟨J,hJ⟩ := Strict.weak_lipschitz D 1
  refine ⟨J,fun k => hJ (F.weakMode_mem k j) (F.weakMode_weak k j) ?_ (F.weakMode_norm k j).le⟩
  rw [abs_of_pos (eigen_pos _ _)]
  exact hD (mem_range_self k)

theorem Family.continuous_modes (h : Approaches P R) (j : ℕ)
    (f : ℕ → Plane → ℝ) (hrep : ∀ k, ScalarMode F k j (f k))
    (hc : ∀ k, ContinuousOn (f k) (F.outer k).pts) :
    ∃ J : ℝ≥0, ∀ k, LipschitzOnWith J (f k) (F.outer k).pts := by
  obtain ⟨J,hJ⟩ := F.uniform_modes h j
  refine ⟨J,?_⟩
  intro k
  obtain ⟨g,hg,he⟩ := hJ k
  have hi : EqOn (f k) g (interior (F.outer k).pts) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
      ((hc k).mono interior_subset) hg.continuous.continuousOn
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae (hrep k),ae_restrict_of_ae he] with p hp hp' he'
    exact (hp' hp).symm.trans he'
  have he' : EqOn (f k) g (F.outer k).pts := by
    intro p hp
    by_cases h : p ∈ interior (F.outer k).pts
    · exact hi h
    have hb : p ∈ frontier (F.outer k).pts := ⟨subset_closure hp,h⟩
    exact (continuous_trace (F.weakMode_mem k j) (hc k) (hrep k) p hb).trans
      (continuous_trace (F.weakMode_mem k j) hg.continuous.continuousOn
        (he.mono fun _ hp _ => hp) p hb).symm
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [he' hx,he' hy]
  exact hg.dist_le_mul _ _

end Polygon.Capacity.Dirichlet
