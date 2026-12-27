import Polygon.Secants

/-! # Lower bound from a family of sampled differentials

Failure of the bound produces a unit limiting secant annihilated by
every row. Only strict differentiability at the centre is needed, even
when the two moving arguments are much closer to each other than to it. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Metric Set

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restricting to a subset permits a rank condition just on its limiting
secants. In particular the subset need not have interior in the ambient
space of invariant coordinates. -/
def LimitDirection (S : Set E) (v : E) : Prop :=
  ∃ x y : ℕ → E, (∀ k, x k ∈ S) ∧ (∀ k, y k ∈ S) ∧ (∀ k, x k ≠ y k) ∧
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
    Tendsto (fun k => ‖x k - y k‖⁻¹ • (x k - y k)) atTop (𝓝 v)

theorem lower_on (S : Set E) (F : ι → E → ℝ) (a : ι → E →L[ℝ] ℝ)
    (hd : ∀ i, HasStrictFDerivAt (F i) (a i) 0)
    (hs : ∀ v, ‖v‖ = 1 → LimitDirection S v → (∀ i, a i v = 0) → False) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x y : E, x ∈ S → y ∈ S → ‖x‖ < r → ‖y‖ < r →
      ∀ δ : ℝ, 0 ≤ δ → (∀ i, |F i x - F i y| ≤ δ) → ‖x-y‖ ≤ C*δ := by
  by_contra! h
  choose x y h₁ h₂ hx hy δ hδ hm ht using fun k : ℕ =>
    h (step k) (k+1) (step_pos k) (by positivity)
  let B := fun k => ‖x k - y k‖
  have hB (k) : 0 < B k := lt_of_le_of_lt (mul_nonneg (by positivity) (hδ k)) (ht k)
  have hp : Tendsto x atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hx k).le) step_lim)
  have hq : Tendsto y atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hy k).le) step_lim)
  let z := fun k => (B k)⁻¹ • (x k - y k)
  have hz (k) : z k ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hB k).le)]
    exact inv_mul_cancel₀ (hB k).ne'
  obtain ⟨v,hv,φ,hφ,hl⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq hz
  rw [mem_sphere,dist_zero_right] at hv
  refine hs v hv ⟨x ∘ φ,y ∘ φ,fun k => h₁ (φ k),fun k => h₂ (φ k),
    fun k => norm_sub_pos_iff.mp (hB (φ k)),hp.comp hφ.tendsto_atTop,
    hq.comp hφ.tendsto_atTop,hl⟩ ?_
  intro i
  have hsmall : Tendsto (fun k => (F i (x k) - F i (y k)) / B k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) step_lim
    rw [norm_div,Real.norm_of_nonneg (hB k).le,Real.norm_eq_abs,step,
      div_le_div_iff₀ (hB k) (by positivity),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (hm k i) (by positivity)).trans (ht k).le
  exact tendsto_nhds_unique (secant (hd i) (hp.comp hφ.tendsto_atTop)
    (hq.comp hφ.tendsto_atTop) (fun k => hB (φ k)) (fun _ => le_rfl) hl)
    (hsmall.comp hφ.tendsto_atTop)

/-- Full rank suffices for the local estimate on all coordinate pairs. -/
theorem lower [Fintype ι] (F : ι → E → ℝ) (a : ι → E →L[ℝ] ℝ)
    (hd : ∀ i, HasStrictFDerivAt (F i) (a i) 0)
    (hs : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x y : E, ‖x‖ < r → ‖y‖ < r →
      ∀ δ : ℝ, 0 ≤ δ → (∀ i, |F i x - F i y| ≤ δ) → ‖x-y‖ ≤ C*δ := by
  have h (v : E) (hv : ‖v‖ = 1) (_ : LimitDirection univ v) (ha : ∀ i, a i v = 0) : False := by
    obtain ⟨L,hL,hv'⟩ := exists_dual_vector ℝ v (hv.trans_ne one_ne_zero)
    have hm : L ∈ Submodule.span ℝ (range a) := by rw [hs]; exact Submodule.mem_top
    have hz : L v = 0 := by
      clear hL hv'
      induction hm using Submodule.span_induction with
      | mem f hf => obtain ⟨i,rfl⟩ := hf; exact ha i
      | zero => rfl
      | add x y _ _ hx hy => simp [hx,hy]
      | smul r x _ hx => simp [hx]
    exact one_ne_zero (hv.symm.trans (hv'.symm.trans hz))
  simpa only [mem_univ,true_implies] using lower_on univ F a hd h

end Polygon.HeatSample
