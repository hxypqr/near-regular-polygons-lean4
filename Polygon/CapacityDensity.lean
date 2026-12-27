import Mathlib

/-! Smooth approximation of moving continuous quotients and weak
compactness of their accompanying energy measures. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]

theorem uniform_tests (T : Subalgebra ℝ C(Ω,ℝ)) (hT : T.SeparatesPoints)
    {f : ℕ → C(Ω,ℝ)} {g : C(Ω,ℝ)} (hf : Tendsto f atTop (𝓝 g))
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : T, (∀ z, |(t.val z)^2 - (g z)^2| ≤ ε^2) ∧ ∀ᶠ i in atTop, ‖f i-t.val‖ ≤ ε := by
  have hc : ContinuousAt (fun a : C(Ω,ℝ) => a^2) g := by fun_prop
  have hu : ∀ᶠ a : C(Ω,ℝ) in 𝓝 g, dist (a^2) (g^2) < ε^2 ∧ dist a g < ε/2 :=
    (hc.eventually (Metric.ball_mem_nhds _ (pow_pos he 2))).and
      (Metric.ball_mem_nhds _ (half_pos he))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hu
  obtain ⟨t,ht⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints T hT g δ hδ
  obtain ⟨h₁,h₂⟩ := hh (y := t.val) (by rwa [dist_eq_norm])
  refine ⟨t,fun z => ?_,?_⟩
  · have h : dist ((t.val^2) z) ((g^2) z) ≤ ε^2 := (ContinuousMap.dist_apply_le_dist z).trans h₁.le
    simpa only [Real.dist_eq,ContinuousMap.pow_apply] using h
  · filter_upwards [Metric.tendsto_nhds.mp hf _ (half_pos he)] with i hi
    rw [← dist_eq_norm]
    refine (dist_triangle_right _ _ g).trans ?_
    linarith

variable [MeasurableSpace Ω] [BorelSpace Ω]

theorem weak_compactness (m : ℕ → ProbabilityMeasure Ω) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure Ω), StrictMono φ ∧
      ∀ f : C(Ω,ℝ), Tendsto (fun i => ∫ z, (f z)^2 ∂(m (φ i) : Measure Ω)) atTop
        (𝓝 (∫ z, (f z)^2 ∂(μ : Measure Ω))) := by
  obtain ⟨μ,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq m
  refine ⟨φ,μ,hφ,fun f => ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.mkOfCompact (f^2))

end Polygon.Capacity
