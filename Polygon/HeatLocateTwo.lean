import Polygon.HeatLocateLimit
import Polygon.OrbitFactorBody

/-! # Compactness from two fixed positive heat times

An upper bound at the earlier time and a positive lower bound at the
later time keep the first eigenvalue bounded. An upper bound at the
earlier time alone bounds the counting function. Together these give
compactness up to isometry by the strip and packing estimates. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Real Finset
variable {K R : Body} {a b c C : ℝ}

theorem heat_strict_pos (K : Body) (ha : 0 < a) : 0 < heat K a :=
  (exp_pos _).trans_le ((heat_summable K ha).le_tsum 0 (fun _ _ => (exp_pos _).le))

theorem first_from_pair (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hu : heat K a ≤ C) (hl : c ≤ heat K b) :
    eigen K 0 ≤ log (C/c) / (b-a) := by
  have hC := (heat_strict_pos K ha).trans_le hu
  rw [le_div_iff₀ (sub_pos.mpr hab),le_log_iff_exp_le (div_pos hC hc),le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans (le_trans ?_ hu)
  rw [heat,heat,← tsum_mul_left]
  apply ((heat_summable K (ha.trans hab)).mul_left _).tsum_le_tsum _ (heat_summable K ha)
  intro k
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (eigen_ordered K (Nat.zero_le k)) (sub_pos.mpr hab).le]

theorem index_from_heat (ha : 0 < a) (C B : ℝ) :
    ∃ j : ℕ, ∀ K : Body, heat K a ≤ C → B < eigen K j := by
  obtain ⟨j,hj⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const
    (exp_pos (-a*B))).eventually_gt_atTop C).exists
  refine ⟨j,fun K hu => ?_⟩
  by_contra! hj'
  apply hj.not_ge
  calc
    (j:ℝ) * exp (-a*B) = ∑ _k ∈ range j, exp (-a*B) := by simp
    _ ≤ ∑ k ∈ range j, exp (-a*eigen K k) := by
      apply sum_le_sum
      intro k hk
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        ((eigen_ordered K (mem_range.mp hk).le).trans hj') (neg_nonpos.mpr ha.le))
    _ ≤ heat K a := (heat_summable K ha).sum_le_tsum _ (fun _ _ => (exp_pos _).le)
    _ ≤ C := hu

theorem compact_from_pair (ha : 0 < a) (hab : a < b) (hc : 0 < c) (C : ℝ)
    {P : ℕ → Body} (h : ∀ᶠ i in atTop, heat (P i) a ≤ C ∧ c ≤ heat (P i) b) :
    ∃ W φ, StrictMono φ ∧ Approaches (P ∘ φ) W := by
  let M := log (C/c) / (b-a)
  have H := Selection.inradius strip
  obtain ⟨r,hr,hi⟩ := H M
  obtain ⟨B,hB⟩ := Selection.long_domain (fun h => Trials.disk_bound h) hr
  obtain ⟨j,hj⟩ := index_from_heat ha C B
  apply Selection.select H P M (2*(2*((j+1:ℕ):ℝ)*r))
  filter_upwards [h] with i hi'
  have he := first_from_pair ha hab hc hi'.1 hi'.2
  exact ⟨he,hB _ j (hi _ he) (hj _ hi'.1)⟩

theorem pair_selection (ha : 0 < a) (hab : a < b) {P : ℕ → Body}
    (h₁ : Tendsto (fun i => heat (P i) a) atTop (𝓝 (heat R a)))
    (h₂ : Tendsto (fun i => heat (P i) b) atTop (𝓝 (heat R b))) :
    ∃ W φ, StrictMono φ ∧ Approaches (P ∘ φ) W := by
  have h := heat_strict_pos R (ha.trans hab)
  apply compact_from_pair ha hab (half_pos h) (heat R a+1)
  filter_upwards [h₁.eventually (gt_mem_nhds (lt_add_one _)),
    h₂.eventually (lt_mem_nhds (half_lt_self h))] with i hi hj
  exact ⟨hi.le,hj.le⟩

/-- Once the exact fibre of the reference is a single congruence
class, the same observations localize all approximate competitors. -/
theorem locate_fibre {m : ℕ} {u : Fin m → ℝ} (ht : ∀ i, 0 < u i)
    {i j : Fin m} (hij : u i < u j)
    (he : ∀ K : Body, (∀ l, heat K (u l) = heat R (u l)) → Congruent K R)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P K : Body, gap P R < ε →
      (∀ l, |heat P (u l) - heat K (u l)| ≤ ε) → gap K R < r := by
  by_contra! h
  choose P K hp hm hk using fun k : ℕ => h (step k) (step_pos k)
  have lim (l : Fin m) :
      Tendsto (fun k => heat (K k) (u l)) atTop (𝓝 (heat R (u l))) := by
    have hd : Tendsto (fun k => heat (P k) (u l) - heat (K k) (u l)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ step_lim
      exact Eventually.of_forall fun k => by rw [Real.norm_eq_abs]; exact hm k l
    simpa only [sub_sub_cancel,sub_zero] using
      (heat_limit (P:=P) (approaches_of_lt hp) (ht l)).sub hd
  obtain ⟨W,φ,hφ,hw⟩ := pair_selection (ht i) hij (lim i) (lim j)
  have hw' := he W fun l =>
    tendsto_nhds_unique (heat_limit hw (ht l)) ((lim l).comp hφ.tendsto_atTop)
  unfold Approaches at hw
  obtain ⟨k,hk'⟩ := (hw.eventually (gt_mem_nhds hr)).exists
  exact (hk (φ k)).not_gt ((gap_congr_right _ hw').trans_lt hk')

end Polygon.HeatSample
