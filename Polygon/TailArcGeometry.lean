import Polygon.TailArcArea
import Polygon.TailArcPerimeter
import Polygon.TailArcEstimate

/-! # A common interval for the analytic geometry of the marked hull -/
noncomputable section
namespace Polygon.Tail
open Filter Set Topology OrbitMark OrbitFactor Physical MeasureTheory Metric
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body}

lemma short_segments {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : V → Prop} (h : ∀ᶠ x in 𝓝 (0:V), q x) :
    ∀ᶠ x in 𝓝 (0:V), ∀ s ∈ Icc (0:ℝ) 1, q (s • x) := by
  obtain ⟨r,hr,hq⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0:V) hr] with x hx s hs
  apply hq
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
    (by simpa only [mem_ball,dist_zero_right] using hx)

lemma short_analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (h : AnalyticAt ℝ f 0) :
    ∀ᶠ x in 𝓝 (0:V), ContDiffOn ℝ ∞ (fun s : ℝ => f (s • x)) (Icc 0 1) := by
  filter_upwards [short_segments h.eventually_analyticAt] with x hx s hs
  let J := ContinuousLinearMap.toSpanSingleton ℝ x
  have hu : AnalyticAt ℝ f (J s) := hx s hs
  exact (hu.comp (J.analyticAt s)).contDiffAt.contDiffWithinAt

set_option maxHeartbeats 900000 in
theorem shape_terms (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), Quadratic (fun t s => CornerRate.twoTerms (path hn hR x s) t) := by
  filter_upwards [arc_terms hn hR,short_segments (area_fan hn hR),
    short_analytic (Fan.perimeter_analytic hn hR)] with x h ha hp
  apply h
  · have hg : ContDiff ℝ ∞ (fun s : ℝ => ∑ i, jac (s • x) i * volume.real (cell i)) := by
      apply ContDiff.sum
      intro i _
      unfold jac
      fun_prop
    exact hg.contDiffOn.congr ha
  exact hp

end Polygon.Tail
