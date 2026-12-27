import Polygon.TailArcAngle
import Polygon.TailArcMixedSample

/-! The unconditional angular expectation is read from the true heat
trace. A sample-dependent interval of exactness suffices because the
geometric error is bounded by an integrable function. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open MeasureTheory Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
variable {n : ℕ} [NeZero n] {R : Body}

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}

private lemma coefficient_limit (D : Bounds L K) (f : Ω → ℝ)
    (he : ∀ z, ∃ l : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ),
      sample K s L.path z = area K - s*l + s^2 * f z) :
    Tendsto (corner K) (𝓝[>] 0) (𝓝 (∫ z, f z ∂L.μ)) := by
  have ht : Tendsto step atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall step_pos⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually D.bound)
  have hb : ∀ᵐ z ∂L.μ, ∀ i : ℕ, N ≤ i → ‖D.error (step i) z‖ ≤ D.envelope z := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : N ≤ i
    · filter_upwards [hN i hi] with z hz _
      exact hz
    exact Eventually.of_forall fun _ h => (hi h).elim
  have hlim : ∀ᵐ z ∂L.μ, Tendsto (fun s => D.error s z) (𝓝[>] (0:ℝ)) (𝓝 (f z)) := by
    filter_upwards [hb] with z hz
    obtain ⟨l, hl⟩ := he z
    have hcoef : D.length z = l := by
      have hr := step_lim.mul_const (D.envelope z + ‖f z‖)
      rw [zero_mul] at hr
      apply sub_eq_zero.mp
      apply tendsto_nhds_unique (show Tendsto (fun _ : ℕ => D.length z-l)
        atTop (𝓝 (D.length z-l)) from tendsto_const_nhds)
      apply squeeze_zero_norm' _ hr
      filter_upwards [eventually_ge_atTop N, ht.eventually hl] with i hi h
      have hs := step_pos i
      have heq : D.length z-l = step i * (D.error (step i) z - f z) := by
        rw [Bounds.error, deviation, h]
        field_simp
        ring
      rw [heq, norm_mul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hz i hi) le_rfl)) hs.le
    apply tendsto_const_nhds.congr'
    filter_upwards [hl, self_mem_nhdsWithin] with s hs (hs' : 0 < s)
    rw [Bounds.error, deviation, hs, hcoef]
    field_simp
    ring
  exact (tendsto_integral_filter_of_dominated_convergence D.envelope D.measurable
    D.bound D.envelope_int hlim).congr' (D.integral.mono fun _ he => he.symm)

theorem NormalData.corner_limit {p : space n} (h : NormalData K p) (D : Bounds L K)
    (hc : ∀ z, IsCompact (L.path z)) :
    Tendsto (corner K) (𝓝[>] 0)
      (𝓝 (∫ z, fanSum (theta p) (delta p) (L.path z) ∂L.μ)) := by
  refine coefficient_limit D _ fun z => ?_
  refine ⟨∑ i, dist (displaced p i) (displaced p (i+1)) *
    CornerRate.support (L.path z) (theta p i), ?_⟩
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i,
      s * edgeWidth (CornerRate.support (L.path z)) (theta p i)
        (delta p (i-1)) (delta p i) < dist (displaced p i) (displaced p (i+1)) := by
    refine eventually_all.mpr fun i => ?_
    have hh := ht.mul_const (edgeWidth (CornerRate.support (L.path z)) (theta p i)
      (delta p (i-1)) (delta p i))
    rw [zero_mul] at hh
    exact hh.eventually (gt_mem_nhds (h.side_pos i))
  filter_upwards [hw, self_mem_nhdsWithin] with s hs (hs' : 0 < s)
  exact h.sample_mixed L.path z (hc z) ⟨_, L.origin z⟩ hs'.le hs

theorem NormalData.angle_limit {p : space n} (h : NormalData K p) :
    Tendsto (fun s => corner K s / (2*π)) (𝓝[>] 0) (𝓝 (angleMean p)) :=
  (h.corner_limit (angleBounds K) (Construction.standardMotion Kernel.heat_diagonal).compact).div_const _

end Polygon.Tail.Fan

