import Polygon.TailArcHeatLine
import Polygon.TailMarked

/-! # Heat derivatives on a time-independent neighbourhood of marked arcs

At contour height zero the squared resolvent itself agrees with a single
analytic map on a neighbourhood of the regular marking. Shrinking this
neighbourhood to a ball keeps the entire segment inside it, simultaneously
for every heat time and every derivative order. -/

noncomputable section
namespace Polygon
namespace Tail
open Real Filter Topology Set OrbitMark OrbitFactor Metric

variable {n : ℕ} [NeZero n] {R : Body}

/-- The analytic germ before applying either time-dependent Laplace integral. -/
theorem marked_resolvent (hn : 3 ≤ n) (hR : Regular n R) :
    AnalyticAt ℝ (fun x => resolvent (body hn hR x) 0) 0 := by
  have hr : Resolvents hn hR (Fan.chart n) :=
    (physical_pieces hn hR).smooth.change.fan.affine.analytic.coefficients.pullback.forms.pencils.resolvents
  obtain ⟨c,A,hc,h⟩ := hr.bounds
  obtain ⟨F,hF,_,he⟩ := h 0 (Or.inl rfl)
  have ha : AnalyticAt ℝ F (Fan.chart n 0) := by
    rw [map_zero]
    exact (hF _ (mem_ball_self (by simpa [window] using hc))).restrictScalars
  exact (ha.comp ((Fan.chart n).analyticAt 0)).congr he

private lemma radial {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → Rays} (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ x in 𝓝 (0 : V), ∀ j : ℕ,
      ContDiffOn ℝ j (fun s : ℝ => f (s • x)) (Icc 0 1) := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0 : V) hr] with x hx j s hs
  have h : dist (s • x) 0 < r := by
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
      (by simpa only [mem_ball,dist_zero_right] using hx)
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  have hu : AnalyticAt ℝ f (L s) := ha h
  exact (hu.comp (L.analyticAt s)).contDiffAt.contDiffWithinAt

set_option maxHeartbeats 800000 in
theorem arc_profiles (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), ∀ j : ℕ,
      ContDiffOn ℝ j (fun s => resolvent (path hn hR x s) 0) (Icc 0 1) :=
  radial (V := ↥(space n)) (marked_resolvent hn hR)

open ArcHeat

theorem arc_heat (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t →
      ContDiffOn ℝ j (fun s => heat (path hn hR x s) t) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1,
        ‖iteratedDerivWithin j (fun r => heat (path hn hR x r) t) (Icc 0 1) s‖ ≤ B*(t⁻¹)^2 := by
  filter_upwards [arc_profiles hn hR] with x hx j
  have h := along hx (fun _ ht => ordinary ht)
    (mul_nonneg (show 0 ≤ (4*π)⁻¹ by positivity) cost_nonneg) 2
    (fun _ ht => ordinary_bound ht) j
  simpa only [Function.comp_def,ordinary_eq] using h

theorem arc_U (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t →
      ContDiffOn ℝ j (fun s => U (path hn hR x s) t) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1,
        ‖iteratedDerivWithin j (fun r => U (path hn hR x r) t) (Icc 0 1) s‖ ≤ B*t⁻¹ := by
  filter_upwards [arc_profiles hn hR] with x hx j
  have h := along hx (fun _ ht => normalized ht) cost_nonneg 1
    (fun _ ht => normalized_bound ht) j
  simpa only [Function.comp_def,normalized_eq,pow_one] using h

end Tail
end Polygon
