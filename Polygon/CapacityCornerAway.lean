import Polygon.CapacityBesselBoundaryInputs

/-! A regular patch away from the vertices can be rescaled to use
any prescribed upper constant at least one. This separates the
constants in the corner estimates from those on the side strips. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real MeasureTheory Dirichlet
open scoped NNReal

attribute [local instance] Dirichlet.separable

def Away (K : Body) (r : ℝ) (p : Plane) :=
  ∀ v ∈ K.pts.extremePoints ℝ, r ≤ dist p v

lemma scale_regular {f g : Plane → ℝ} {p : Plane} {c : ℝ} {L D : ℝ≥0}
    (h : RegularChart f g p c L) (hu : 1 ≤ D) :
    RegularChart f g p (c / ((L:ℝ)+1)) D := by
  let t := (L:ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  have hL : (L:ℝ) ≤ D * t := by
    have hd : (1:ℝ) ≤ D := by exact_mod_cast hu
    exact (show (L:ℝ) ≤ t from le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_left ht.le hd)
  obtain ⟨s,a,b,d,hs,ha,hb,hx⟩ := h
  have hdiv {u : Plane → ℝ} (hl : LipschitzOnWith L u s) :
      LipschitzOnWith D (fun p => u p / t) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos ht,← Real.dist_eq,div_le_iff₀ ht]
    exact (hl.dist_le_mul _ hx _ hy).trans (by
      rw [mul_right_comm (D:ℝ)]
      exact mul_le_mul_of_nonneg_right hL dist_nonneg)
  refine ⟨s,fun p => a p / t,fun p => b p / t,fun p => d p * t,hs,hdiv ha,hdiv hb,?_⟩
  intro q hq
  obtain ⟨hn,h₁,h₂,h₃,h₄,h₅⟩ := hx q hq
  rw [h₁,h₂,abs_div,abs_div,abs_of_pos ht]
  exact ⟨mul_ne_zero hn ht.ne',by field_simp,by field_simp,
    (div_le_iff₀ ht).mpr (h₃.trans hL),(div_le_iff₀ ht).mpr (h₄.trans hL),
    div_le_div_of_nonneg_right h₅ ht.le⟩

variable {A R : Body} {P K : ℕ → Body}

/-- The corner regularity assumptions are expressed in Cartesian
coordinates, independently of the geometry of the selected sectors. -/
structure Modes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  represents : ∀ k j, ScalarMode F k j (u k j)
  positive : ∀ k, ∀ p ∈ interior (F.outer k).pts, 0 < u k 0 p
  lip : ∀ j, ∃ C : ℝ≥0, ∀ k, LipschitzOnWith C (u k j) (F.outer k).pts
  smooth : ∀ k j, ∀ p ∈ (F.outer k).pts,
    p ∉ (F.outer k).pts.extremePoints ℝ → ContDiffAt ℝ 2 (u k j) p
  extension : ∀ k j, ∃ G : Plane → ℝ, Continuous G ∧
    ∀ᵐ p ∂volume, G p = inclusion A ((F.spaces.pair k).outerMode j) p
  away : ∀ j, ∀ r > 0, ∃ (c : ℝ) (L : ℝ≥0), 0 < c ∧
    ∀ k, ∀ p ∈ interior (F.outer k).pts, Away (F.outer k) r p →
      RegularChart (u k j) (u k 0) p c L
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun k => u k j p) atTop (𝓝 (v j p))

end Polygon.Capacity.Corner
