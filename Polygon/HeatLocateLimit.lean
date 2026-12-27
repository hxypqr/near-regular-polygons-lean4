import Polygon.RegularInverse
import Polygon.FiniteCompact

/-! # Continuity and localization from a countable heat experiment

Compactness is needed only for a diagonal sequence. Each heat sample
passes to the limit by domination at a fixed fraction of its time. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Metric

theorem heat_limit {P : ℕ → Body} {K : Body} (hp : Approaches P K)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => heat (P i) t) atTop (𝓝 (heat K t)) := by
  obtain ⟨c,hc⟩ := K.inside
  obtain ⟨b,hb,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have hr : 0 < b/2 := half_pos hb
  have hi : closedBall c (2*(b/2)) ⊆ K.pts := by rw [mul_div_cancel₀ _ two_ne_zero]; exact hball
  unfold heat
  refine tendsto_tsum_of_dominated_convergence
    (heat_summable K (show 0 < t/4 by positivity)) ?_ ?_
  · exact fun j => ((Selection.spectral_continuity scaled_inclusion hp j).const_mul (-t)).rexp
  · have hh : 0 < (1-(1:ℝ)/2)*(b/2) := by positivity
    unfold Approaches at hp
    filter_upwards [hp.eventually (gt_mem_nhds hh)] with i h j
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    have hlow := (Selection.two_sides scaled_inclusion hr (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) hi h j).1
    linarith only [mul_le_mul_of_nonneg_left hlow ht.le]

theorem locate_of_samples {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (he : ∀ K : ℕ → Body,
      (∀ m : ℕ, Tendsto (fun i => heat (K i) (t m)) atTop (𝓝 (heat R (t m)))) →
      ∀ j : ℕ, Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j)))
    {r : ℝ} (hr : 0 < r) :
    ∃ (ε : ℝ) (J : ℕ), 0 < ε ∧ ∀ P K : Body, gap P R < ε →
      (∀ j : ℕ, j < J → |heat P (t j) - heat K (t j)| ≤ ε) → gap K R < r := by
  by_contra! h
  choose P K hp hm hk using fun i : ℕ => h (step i) (i+1) (step_pos i)
  have lim : ∀ j : ℕ, Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j)) := by
    apply he K
    intro j
    have hd : Tendsto (fun i => heat (P i) (t j) - heat (K i) (t j)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ step_lim
      filter_upwards [eventually_ge_atTop j] with i hi
      rw [Real.norm_eq_abs]
      exact hm i j (by omega)
    simpa only [sub_sub_cancel,sub_zero] using
      (heat_limit (P:=P) (approaches_of_lt hp) (ht j)).sub hd
  let S := Selection.finite_compactness R
  obtain ⟨W,φ,hφ,hw⟩ := S.selection K lim
  have heq : eigen W = eigen R := funext fun j =>
    tendsto_nhds_unique (S.continuous hw j) ((lim j).comp hφ.tendsto_atTop)
  have hc := regular_inverse hn hR W heq
  unfold Approaches at hw
  obtain ⟨i,hi⟩ := (hw.eventually (gt_mem_nhds hr)).exists
  exact not_lt_of_ge (hk (φ i)) (lt_of_le_of_lt (gap_congr_right _ hc) hi)

end Polygon.HeatSample
