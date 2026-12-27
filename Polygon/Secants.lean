import Polygon.Basic

/-! Normalized secants of invariant coordinates. Both points may move. -/
noncomputable section
open Filter Topology Metric
namespace Polygon
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem secant {F : E → ℝ} {A : E →L[ℝ] ℝ} (hd : HasStrictFDerivAt F A 0)
    {x y : ℕ → E} {B : ℕ → ℝ} {v : E}
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hp : ∀ i, 0 < B i) (hb : ∀ i, ‖x i - y i‖ ≤ B i)
    (hv : Tendsto (fun i => (B i)⁻¹ • (x i - y i)) atTop (𝓝 v)) :
    Tendsto (fun i => (F (x i) - F (y i)) / B i) atTop (𝓝 (A v)) := by
  have hrem : Tendsto (fun i =>
      (F (x i) - F (y i) - A (x i - y i)) / B i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(hx.prodMk_nhds hy).eventually
      (hd.isLittleO.def (half_pos hε))] with i hi
    rw [dist_zero_right, norm_div, Real.norm_of_nonneg (hp i).le, div_lt_iff₀ (hp i)]
    exact lt_of_le_of_lt (hi.trans (mul_le_mul_of_nonneg_left (hb i) (half_pos hε).le))
      (mul_lt_mul_of_pos_right (half_lt_self hε) (hp i))
  have h := hrem.add ((A.continuous.tendsto v).comp hv)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with i
  simp only [Function.comp_apply, map_smul, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

/-- Compactness on the closed unit ball, including the two endpoint cases. -/
theorem normalize {z : ℕ → E} {b B : ℕ → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 < B i) (hB : ∀ i, B i = b i + ‖z i‖) :
    ∃ (φ : ℕ → ℕ) (v : E) (β : ℝ), StrictMono φ ∧ 0 ≤ β ∧ β + ‖v‖ = 1 ∧
      Tendsto (fun i => (B (φ i))⁻¹ • z (φ i)) atTop (𝓝 v) ∧
      Tendsto (fun i => b (φ i) / B (φ i)) atTop (𝓝 β) := by
  let w := fun i => (B i)⁻¹ • z i
  have hw (i) : b i / B i + ‖w i‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp i).le),
      ← div_eq_inv_mul, ← add_div, ← hB i, div_self (hp i).ne']
  have mem (i) : w i ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_left (div_nonneg (hb i) (hp i).le)).trans (hw i).le
  obtain ⟨v, vm, φ, mono, lim⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq mem
  rw [mem_closedBall, dist_zero_right] at vm
  refine ⟨φ, v, 1 - ‖v‖, mono, sub_nonneg.mpr vm, sub_add_cancel _ _, lim, ?_⟩
  refine (tendsto_const_nhds.sub lim.norm).congr' ?_
  filter_upwards with i
  exact sub_eq_iff_eq_add.mpr (hw (φ i)).symm

theorem normalized_errors {P K : ℕ → Body} {δ B : ℕ → ℝ}
    (hm : ∀ i, Matches (P i) (K i) (i+1) (δ i))
    (hp : ∀ i, 0 < B i) (ht : ∀ i : ℕ, ((i : ℝ)+1) * δ i < B i) (j : ℕ) :
    Tendsto (fun i => (eigen (P i) j - eigen (K i) j) / B i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) _ step_lim
  filter_upwards [eventually_ge_atTop j] with i hi
  rw [norm_div, Real.norm_of_nonneg (hp i).le, Real.norm_eq_abs, step,
    div_le_div_iff₀ (hp i) (by positivity), one_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left (hm i j (by omega)) (by positivity)).trans (ht i).le

/-- Failure at every cutoff produces one sequence, small at each fixed index. -/
theorem bad_sequence {n : ℕ} {R : Body} {B : Body → Body → ℝ}
    (h : ¬ ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon n P → gap P R < r → gap K R < r →
      ∀ δ, 0 ≤ δ → Matches P K J δ → B P K ≤ C * δ) :
    ∃ P K : ℕ → Body, (∀ i, NGon n (P i)) ∧ Approaches P R ∧ Approaches K R ∧
      (∀ i, 0 < B (P i) (K i)) ∧
      ∀ j, Tendsto (fun i => (eigen (P i) j - eigen (K i) j) / B (P i) (K i)) atTop (𝓝 0) := by
  push Not at h
  choose P K hP hp hk δ hδ hm ht using fun i : ℕ =>
    h (step i) (i+1) (i+1) (step_pos i) (by positivity) (by omega)
  have hb (i) := lt_of_le_of_lt (mul_nonneg (by positivity) (hδ i)) (ht i)
  exact ⟨P, K, hP, approaches_of_lt hp, approaches_of_lt hk, hb, normalized_errors hm hb ht⟩

end Polygon
