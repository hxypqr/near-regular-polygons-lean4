import Polygon.Basic

/-! Compactness by the first two eigenvalues and diagonal localization.
The reference body is fixed, while both members of each comparison vary. -/
noncomputable section
open Filter Topology Metric Real
namespace Polygon

structure CompactInputs (R : Body) : Prop where
  continuous : ∀ {P : ℕ → Body} {K}, Approaches P K →
    ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j))
  selection : ∀ (K : ℕ → Body),
    (∀ j, Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j))) →
    ∃ W φ, StrictMono φ ∧ Approaches (K ∘ φ) W

/-- Alternative compactness criterion using only the first two eigenvalues. -/
structure TwoModeInputs (R : Body) : Prop where
  simple : eigen R 0 < eigen R 1
  continuous : ∀ {P : ℕ → Body} {K}, Approaches P K →
    ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j))
  /-- The trial-sine inequality, cleared of the diameter denominator. -/
  trial : ∀ (K : Body) (s : ℝ), 0 < s → s < 1 →
    (eigen K 1 - eigen K 0 / (1 - s)^2) * (diam K.pts)^2 ≤ π^2 / s^2
  /-- Blaschke selection plus the strip bound preventing collapse. -/
  select : ∀ (K : ℕ → Body) (M D : ℝ),
    (∀ᶠ i in atTop, eigen (K i) 0 ≤ M ∧ diam (K i).pts ≤ D) →
    ∃ W φ, StrictMono φ ∧ Approaches (K ∘ φ) W

variable {R : Body}

theorem diameter_selection (S : TwoModeInputs R) (K : ℕ → Body)
    (lim : ∀ j, Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j))) :
    ∃ W φ, StrictMono φ ∧ Approaches (K ∘ φ) W := by
  have hcont : ContinuousAt (fun x : ℝ => eigen R 1 - eigen R 0 / (1-x)^2) 0 := by
    fun_prop (disch := norm_num)
  have hpos : 0 < eigen R 1 - eigen R 0 / (1-(0:ℝ))^2 := by simpa using S.simple
  have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < 1 ∧ 0 < eigen R 1 - eigen R 0 / (1-s)^2 :=
    by
      have e : ∀ᶠ s : ℝ in 𝓝 0, s < 1 ∧ 0 < eigen R 1 - eigen R 0 / (1-s)^2 :=
        (show ∀ᶠ s : ℝ in 𝓝 0, s < 1 from gt_mem_nhds zero_lt_one).and (hcont.eventually (lt_mem_nhds hpos))
      filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with s hs h
      exact ⟨hs, h⟩
  obtain ⟨s, hs, hs', hgap⟩ := ev.exists
  let c := (eigen R 1 - eigen R 0 / (1-s)^2) / 2
  have hc : 0 < c := half_pos hgap
  have gl := (lim 1).sub ((lim 0).div_const ((1-s)^2))
  refine S.select K (eigen R 0 + 1) (sqrt ((π^2 / s^2) / c)) ?_
  filter_upwards [(lim 0).eventually (gt_mem_nhds (lt_add_one _)),
    gl.eventually (lt_mem_nhds (half_lt_self hgap))] with i hi gi
  refine ⟨hi.le, Real.le_sqrt_of_sq_le ?_⟩
  rw [le_div_iff₀ hc, mul_comm]
  exact (mul_le_mul_of_nonneg_right gi.le (sq_nonneg _)).trans (S.trial _ s hs hs')

theorem TwoModeInputs.compact (S : TwoModeInputs R) : CompactInputs R :=
  ⟨S.continuous, diameter_selection S⟩

/-- A diagonal sequence matching progressively longer spectra converges at
every fixed index. No uniform-in-index continuity is assumed. -/
theorem diagonal {P K : ℕ → Body} (S : CompactInputs R) (hp : Approaches P R)
    (he : ∀ i, Matches (P i) (K i) (i+1) (step i)) (j : ℕ) :
    Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j)) := by
  have hd : Tendsto (fun i => eigen (P i) j - eigen (K i) j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) _ step_lim
    filter_upwards [eventually_ge_atTop j] with i hi
    rw [Real.norm_eq_abs]
    exact he i j (by omega)
  simpa only [sub_sub_cancel, sub_zero] using (S.continuous hp j).sub hd

/-- Globalize any prescribed local radius using finitely many eigenvalues. -/
theorem localize (S : CompactInputs R)
    (hR : ∀ W, eigen W = eigen R → Congruent W R) {r : ℝ} (hr : 0 < r) :
    ∃ (ε : ℝ) (J : ℕ), 0 < ε ∧ ∀ P K, gap P R < ε →
      Matches P K J ε → gap K R < r := by
  by_contra h
  push Not at h
  choose P K hp hm hk using fun i : ℕ => h (step i) (i+1) (step_pos i)
  have lim := diagonal S (P := P) (K := K) (approaches_of_lt hp) hm
  obtain ⟨W, φ, hφ, hw⟩ := S.selection K lim
  have heq : eigen W = eigen R := funext fun j =>
    tendsto_nhds_unique (S.continuous hw j) ((lim j).comp hφ.tendsto_atTop)
  have hc := hR W heq
  unfold Approaches at hw
  obtain ⟨i, hi⟩ := (hw.eventually (gt_mem_nhds hr)).exists
  exact not_lt_of_ge (hk (φ i)) (lt_of_le_of_lt (gap_congr_right _ hc) hi)

end Polygon
