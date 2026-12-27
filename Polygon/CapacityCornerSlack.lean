import Polygon.CapacityContactNear

/-! A single positive separation radius works against all nonincident
supporting lines, uniformly for every sufficiently late polygon. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Set Filter Topology Real Contact Tangential Metric
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {w v : Fin n → Plane} {b : Fin n → ℝ} {ρ : ℝ}

def Margin (w : Fin n → Plane) (b : Fin n → ℝ) (v : Fin n → Plane) (ρ : ℝ) : Prop :=
  ∀ i j, i ≠ j → i ≠ j+1 → dot (w j) (v i) + ρ < b j

lemma regular_margin (hn : 3 ≤ n) :
    ∃ ρ > 0, Margin (normal n) (fun _ => apothem n) (vertex n) ρ := by
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), Margin (normal n) (fun _ => apothem n) (vertex n) r := by
    unfold Margin
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h₁ : i = j
    · simp [h₁]
    by_cases h₂ : i = j+1
    · simp [h₂]
    have hp := sub_pos.mpr (edge_strict hn j i h₁ h₂)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr _ _
    exact (lt_sub_iff_add_lt'.mp hr)
  obtain ⟨r,hm,hr⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r,hr,hm⟩

theorem margin_limit {W V : ℕ → Fin n → Plane} {B : ℕ → Fin n → ℝ}
    (hw : ∀ i, Tendsto (fun k => W k i) atTop (𝓝 (normal n i)))
    (hv : ∀ i, Tendsto (fun k => V k i) atTop (𝓝 (vertex n i)))
    (hb : ∀ i, Tendsto (fun k => B k i) atTop (𝓝 (apothem n)))
    (hρ : Margin (normal n) (fun _ => apothem n) (vertex n) ρ) :
    ∀ᶠ k in atTop, Margin (W k) (B k) (V k) ρ := by
  unfold Margin
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h₁ : i = j
  · simp [h₁]
  by_cases h₂ : i = j+1
  · simp [h₂]
  filter_upwards [tendsto_order.1 (((hw j).inner (𝕜 := ℝ) (hv i)).add_const ρ |>.sub (hb j)) |>.2 0 (sub_neg.mpr (hρ i j h₁ h₂))] with k hk _ _
  exact sub_neg.mp hk

lemma Margin.slack (h : Margin w b v ρ) (hu : ∀ i, ‖w i‖ = 1)
    {i j : Fin n} (h₁ : i ≠ j) (h₂ : i ≠ j+1) {x : Plane}
    (hx : dist x (v i) ≤ ρ) : dot (w j) x < b j := by
  rw [dist_eq_norm] at hx
  have hh : dot (w j) (x-v i) ≤ ρ := (bound _ _ (hu j)).trans hx
  rw [map_sub] at hh
  linarith [h i j h₁ h₂]

omit [NeZero n] in
lemma strict_inside {x : Plane} (hx : ∀ j, dot (w j) x < b j) : x ∈ interior (region w b) := by
  rw [mem_interior_iff_mem_nhds]
  have hu : ∀ᶠ y in 𝓝 x, ∀ j, dot (w j) y < b j :=
    eventually_all.mpr fun j => ((dot (w j)).continuous_of_finiteDimensional.tendsto _).eventually
      (gt_mem_nhds (hx j))
  exact hu.mono fun _ h j => (h j).le

omit [NeZero n] in
lemma on_boundary {x : Plane} (hx : x ∈ region w b)
    {i : Fin n} (hw : ‖w i‖ = 1) (he : dot (w i) x = b i) :
    x ∈ frontier (region w b) := by
  refine ⟨subset_closure hx,fun hi => ?_⟩
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hz : x + (ε/2) • w i ∈ ball x ε := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hw,mul_one,Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have h := hb hz i
  rw [map_add,he,map_smul,smul_eq_mul,dot_eval,real_inner_self_eq_norm_sq,hw] at h
  linarith

end Polygon.Capacity.Corner
