import Polygon.Basic

/-! Extend real-valued ratios from a moving subdomain while preserving
a uniform error bound against a prescribed ambient limit. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Metric Set Topology
open scoped NNReal

theorem extend_close {X : Type*} [MetricSpace X] [CompactSpace X] {s : Set X}
    {g : X → ℝ} {f : C(X,ℝ)} {L M : ℝ≥0} {ε : ℝ}
    (hg : LipschitzOnWith L g s) (hf : LipschitzWith M f)
    (hε : 0 ≤ ε) (h : ∀ x ∈ s, dist (g x) (f x) ≤ ε) :
    ∃ u : C(X,ℝ), EqOn g u s ∧ LipschitzWith (L + M) u ∧ ‖u - f‖ ≤ ε := by
  obtain ⟨v,hv,he⟩ := hg.extend_real
  let u := fun x => min (max (v x) (f x - ε)) (f x + ε)
  have hm : LipschitzWith M (fun x => f x - ε) := by
    simpa using (hf.sub (LipschitzWith.const ε))
  have hp : LipschitzWith M (fun x => f x + ε) := by
    simpa using (hf.add (LipschitzWith.const ε))
  have hl : LipschitzWith (L + M) u := by
    apply ((hv.max hm).min hp).weaken
    exact max_le (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
      (le_add_of_nonneg_left zero_le)
  refine ⟨⟨u,hl.continuous⟩,?_,hl,?_⟩
  · intro x hx
    have hx' := h x hx
    rw [Real.dist_eq,abs_le] at hx'
    change g x = min (max (v x) (f x - ε)) (f x + ε)
    rw [← he hx,max_eq_left (by linarith),min_eq_left (by linarith)]
  apply (ContinuousMap.norm_le _ hε).mpr
  intro x
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs,abs_le]
  change -ε ≤ min (max (v x) (f x - ε)) (f x + ε) - f x ∧
    min (max (v x) (f x - ε)) (f x + ε) - f x ≤ ε
  constructor
  · rw [le_sub_iff_add_le]
    exact le_min ((show -ε + f x = f x - ε by ring).trans_le (le_max_right _ _)) (by linarith)
  rw [sub_le_iff_le_add,add_comm ε]
  exact min_le_right _ _

end Polygon.Capacity.Dirichlet
