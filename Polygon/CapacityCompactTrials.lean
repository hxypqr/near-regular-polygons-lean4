import Polygon.StrictRellich

/-! The scalar component of bounded subsets of the paired Dirichlet
space is relatively compact. This promotes Rellich's test-function
version to the entire completion. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology Metric

def boundedTrials (A : Body) (M : ℝ) : Set Strict.Scalar :=
  {x | ∃ z ∈ Strict.tests A, z.1 = x ∧ ‖z.1‖ ≤ M ∧ ‖z.2‖ ≤ M}

theorem compact_trials (A : Body) (M : ℝ) :
    IsCompact (closure (boundedTrials A M)) := by
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have he (i : ℕ) : ∃ z ∈ Strict.tests A, dist (x i) z.1 < step i ∧
      ‖z.1‖ ≤ M ∧ ‖z.2‖ ≤ M := by
    obtain ⟨y,⟨z,hz,rfl,hv,hw⟩,hd⟩ := mem_closure_iff.mp (hx i) _ (step_pos i)
    exact ⟨z,hz,hd,hv,hw⟩
  choose z hz hd hv hw using he
  obtain ⟨φ,f,hφ,ht⟩ := Strict.rellich A z M hz hv hw
  have ht' : Tendsto (fun i => x (φ i)) atTop (𝓝 f) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hl := (step_lim.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp ht)
    rw [zero_add] at hl
    exact squeeze_zero (fun _ => dist_nonneg) (fun i =>
      (dist_triangle _ _ _).trans (add_le_add_left (hd (φ i)).le _)) hl
  exact ⟨f,isClosed_closure.mem_of_tendsto ht' (Eventually.of_forall fun i => hx _),φ,hφ,ht'⟩

theorem mem_trials {A : Body} {z : Strict.Pair} {C : ℝ} (hz : z ∈ Strict.H0 A)
    (hv : ‖z.1‖ ≤ C) (hw : ‖z.2‖ ≤ C) :
    z.1 ∈ closure (boundedTrials A (C+1)) := by
  change z ∈ closure (Strict.tests A : Set Strict.Pair) at hz
  obtain ⟨w,hm,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have ht₁ := (continuous_fst.tendsto z).comp ht
  have ht₂ := (continuous_snd.tendsto z).comp ht
  apply isClosed_closure.mem_of_tendsto ht₁
  filter_upwards [ht₁.norm.eventually_lt_const (hv.trans_lt (lt_add_one _)),
    ht₂.norm.eventually_lt_const (hw.trans_lt (lt_add_one _))] with i hi hj
  exact subset_closure ⟨w i,hm i,rfl,hi.le,hj.le⟩

end Polygon.Capacity.Dirichlet
