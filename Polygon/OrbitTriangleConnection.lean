import Polygon.OrbitTriangleTest
import Polygon.TailArcAngleInvariant
import Polygon.TailArcReal

/-! # The geometric rows are evaluations of invariant Taylor series

The same finite collection of directions computes all three rows.
It can be shortened enough to use the actual normal fan on each arc. -/
noncomputable section
namespace Polygon.OrbitFactor.Low
open Set Filter Topology Module OrbitMark OrbitMetric CornerRate Erosion
open MeasureTheory Tail.Physical
open scoped ContDiff
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n] {R : Body}

lemma short_tests (A : Invariants n ι) {q : space n → Prop}
    (hq : ∀ᶠ x in 𝓝 (0:space n), q x) :
    ∃ D : Directions ↥(space n) ι n, Computes A D ∧ ∀ i, q (D.dir i) := by
  obtain ⟨D,hD⟩ := A.projection.directions n
  have hlim (i : Fin D.count) :
      Tendsto (fun r : ℝ => r • D.dir i) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun r : ℝ => r • D.dir i) by fun_prop).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hpos.and (eventually_all.mpr fun i => (hlim i).eventually hq)).exists
  exact ⟨D.shorter r,fun S => (hD S).trans (D.row_shorter hr S).symm,hr'⟩

lemma area_analytic (hn : 3 ≤ n) (hR : Regular n R) :
    AnalyticAt ℝ (area ∘ body hn hR) 0 := by
  have h : ContDiffAt ℝ ω (fun p : space n =>
      ∑ i, jac p i * volume.real (cell i)) 0 := by
    apply ContDiffAt.sum
    intro i _
    unfold jac
    fun_prop
  exact h.analyticAt.congr ((Tail.area_fan hn hR).mono fun _ he => he.symm)

abbrev realLaw := Construction.standardLaw Kernel.heat_diagonal

theorem geometry_tests (hn : 3 ≤ n) (hR : Regular n R) (hc : ClassicalPolygon)
    (A : Invariants n ι) :
    ∃ D : Directions ↥(space n) ι n, Computes A D ∧
      ∃ T : ∀ i, Straight realLaw hn hR (D.dir i) (11/20) (Tail.arcBound hn hR),
      angleRow D T = geom D (fun i s => Tail.Fan.angleCoeff (s • D.dir i)) := by
  obtain ⟨D,hD,hs⟩ := short_tests A ((Tail.marked_arcs hn hR).and
    (Tail.short_segments ((Tail.Fan.normal_data hn hR).and (Tail.Fan.angle_identify hn hc))))
  let T := fun i => Classical.choice (hs i).1
  refine ⟨D,hD,T,?_⟩
  have he (i : Fin D.count) : EqOn (T i).sides.model.constant
      (fun s : ℝ => Tail.Fan.angleCoeff (s • D.dir i)) (Icc 0 1) := by
    intro s h
    obtain ⟨hp,hq⟩ := (hs i).2 s h
    exact ((T i).sides.model.identify_corner (Construction.standardMotion Kernel.heat_diagonal)
      (by norm_num) h hp.twoTerms_limit).trans hq
  unfold angleRow geom
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun r : ℝ => r • D.weight i)
    (congrArg (fun r : ℝ => r / (D.order i).factorial)
      (iteratedDerivWithin_congr (n := D.order i) (he i) (left_mem_Icc.mpr zero_le_one)))

end Polygon.OrbitFactor.Low
