import Polygon.TailArcPerimeterHull
import Polygon.OrbitFactorArcs

/-! One-dimensional Hausdorff measure of the marked boundary, and real
analyticity of its length with respect to all marked displacements. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Selection OrbitMark OrbitFactor Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body}

namespace OrientedHull

variable {v : Fin n → Plane} (h : OrientedHull v)
include h

lemma common_endpoint (i j : Fin n) (hij : i ≠ j) :
    ∃ z : Plane, ∀ x ∈ segment ℝ (v i) (v (i+1)) ∩ segment ℝ (v j) (v (j+1)), x = z := by
  by_cases hj : j = i+1
  · have hj' : j+1 ≠ i := by
      intro he
      have h₀ := h.orientation i
      have h₁ := h.orientation j
      rw [he, hj] at h₁
      unfold wedge at h₀ h₁
      linarith
    have hs := h.off i (j+1) hj' (fun he => hij (add_right_cancel he.symm))
    refine ⟨v j, ?_⟩
    rintro _ ⟨hi, a, b, ha, hb, hab, rfl⟩
    have he := h.line_segment i hi
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
    have hzero : b = 0 := by
      by_contra hn
      have hlt := mul_lt_of_lt_one_right (lt_of_le_of_ne hb (Ne.symm hn)) hs
      linarith [mul_le_of_le_one_right ha (h.bound i j)]
    rw [hzero, add_zero] at hab
    rw [hab, hzero, one_smul, zero_smul, add_zero]
  have hs := h.off i j hij.symm hj
  refine ⟨v (j+1), ?_⟩
  rintro _ ⟨hi, a, b, ha, hb, hab, rfl⟩
  have he := h.line_segment i hi
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  have hzero : a = 0 := by
    by_contra hn
    have hlt := mul_lt_of_lt_one_right (lt_of_le_of_ne ha (Ne.symm hn)) hs
    linarith [mul_le_of_le_one_right hb (h.bound i (j+1))]
  rw [hzero, zero_add] at hab
  rw [hab, hzero, one_smul, zero_smul, zero_add]

lemma perimeter_eq {K : Body} (he : K.pts = convexHull ℝ (range v)) :
    perimeter K = ∑ i, dist (v i) (v (i+1)) := by
  let S := fun i => segment ℝ (v i) (v (i+1))
  have hm (i) : MeasurableSet (S i) := by
    rw [show S i = convexHull ℝ {v i, v (i+1)} from (convexHull_pair _ _).symm]
    exact (Set.Finite.isCompact_convexHull ℝ (by simp)).measurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint (Measure.hausdorffMeasure 1)) S) := by
    haveI := Measure.nullSingletonClass_hausdorff Plane zero_lt_one
    intro i j hij
    obtain ⟨z, hz⟩ := h.common_endpoint i j hij
    apply Set.Subsingleton.measure_zero
    exact fun x hx y hy => (hz x hx).trans (hz y hy).symm
  rw [perimeter, he, h.frontier_eq, Measure.real_def, measure_iUnion₀ hd
    (fun i => (hm i).nullMeasurableSet), tsum_fintype, ENNReal.toReal_sum]
  · simp [S, hausdorffMeasure_segment, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  intro i _
  rw [show S i = segment ℝ (v i) (v (i+1)) from rfl, hausdorffMeasure_segment]
  exact edist_ne_top _ _

end OrientedHull

theorem perimeter_sum (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0 : space n), perimeter (body hn hR p) =
      ∑ i, dist (displaced p i) (displaced p (i+1)) := by
  filter_upwards [oriented_hulls hn, body_actual hn hR] with p h hp
  exact h.perimeter_eq hp

/-- The full perimeter on the marking space is analytic at the base polygon. -/
theorem perimeter_analytic (hn : 3 ≤ n) (hR : Regular n R) :
    AnalyticAt ℝ (perimeter ∘ body hn hR) 0 := by
  have ha : ContDiffAt ℝ ω (fun p : space n =>
      ∑ i, dist (displaced p i) (displaced p (i+1))) 0 := by
    refine ContDiffAt.sum (f := fun i (p : space n) =>
      dist (displaced p i) (displaced p (i+1))) ?_
    intro i _
    simp only [dist_eq_norm]
    refine ContDiffAt.norm ℝ ?_ ?_
    · unfold displaced
      fun_prop
    intro he
    have h := ((oriented_hulls hn).self_of_nhds).orientation i
    rw [sub_eq_zero] at he
    rw [he] at h
    unfold wedge at h
    linarith
  exact ha.analyticAt.congr ((perimeter_sum hn hR).mono fun _ he => he.symm)

theorem perimeter_smooth (hn : 3 ≤ n) (hR : Regular n R) :
    ContDiffAt ℝ ∞ (perimeter ∘ body hn hR) 0 :=
  (perimeter_analytic hn hR).contDiffAt

theorem perimeter_arc (hn : 3 ≤ n) (hR : Regular n R) (x : space n) :
    AnalyticAt ℝ (perimeter ∘ path hn hR x) 0 := by
  have h : ContDiffAt ℝ ω (perimeter ∘ body hn hR) ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact (perimeter_analytic hn hR).contDiffAt
  change AnalyticAt ℝ ((perimeter ∘ body hn hR) ∘ (fun s : ℝ => s • x)) 0
  exact (h.comp 0 (show ContDiffAt ℝ ω (fun s : ℝ => s • x) 0 by fun_prop)).analyticAt

theorem perimeter_regular (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (k : ℕ) :
    ShapeRate.regularCoeff k (perimeter ∘ path hn hR x) :=
  (perimeter_arc hn hR x).contDiffAt.contDiffWithinAt

end Polygon.Tail.Fan

