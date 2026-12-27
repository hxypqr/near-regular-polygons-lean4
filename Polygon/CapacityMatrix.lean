import Mathlib

/-! Finite matrix estimates for the change of spectral projection. Squared
overlaps form a doubly substochastic matrix on a fixed multiplicity block. -/
noncomputable section
namespace Polygon.Capacity
open Filter Finset
open scoped Topology

variable {J : Finset ℕ} {c b : ℕ → ℝ} {M a s t δ : ℝ}

/-- The portion of a diagonal element due to the complementary spectral
subspace lies between zero and the unused mass times the norm bound. -/
lemma complement (hc : ∀ k, 0 ≤ c k) (hM : 0 ≤ M) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ M)
    (hm : ∀ n, ∑ k ∈ range n, c k ≤ 1)
    (hs : Tendsto (fun n => ∑ k ∈ range n, b k*c k) atTop (𝓝 s)) (J : Finset ℕ) :
    0 ≤ s - (∑ k ∈ J, b k*c k) ∧
    s - (∑ k ∈ J, b k*c k) ≤ M * (1-∑ k ∈ J, c k) := by
  have hJ : ∀ᶠ n in atTop, J ⊆ range n := tendsto_finset_range.eventually (eventually_ge_atTop J)
  constructor
  · apply sub_nonneg.mpr
    apply ge_of_tendsto hs
    filter_upwards [hJ] with n hn
    exact sum_le_sum_of_subset_of_nonneg hn (fun k _ _ => mul_nonneg (hb k).1 (hc k))
  · apply le_of_tendsto (hs.sub_const _)
    filter_upwards [hJ] with n hn
    have h := sum_le_sum_of_subset_of_nonneg (f := fun k => M*c k - b k*c k)
      hn (fun k _ _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hb k).2 (hc k)))
    simp only [sum_sub_distrib, ← mul_sum] at h
    linarith [mul_le_mul_of_nonneg_left (hm n) hM]

/-- Spectral gap estimate. Include the zero eigenspace of the extended inverse
by requiring `δ ≤ a²`. Completeness on the ambient disk is unnecessary. -/
lemma gap_bound (hc : ∀ k, 0 ≤ c k) (ha : δ ≤ a^2)
    (hg : ∀ k, k ∉ J → δ ≤ (a-b k)^2)
    (hm : ∀ n, ∑ k ∈ range n, c k ≤ 1)
    (ht : ∀ n, ∑ k ∈ range n, b k ^ 2 * c k ≤ t)
    (hs : Tendsto (fun n => ∑ k ∈ range n, b k*c k) atTop (𝓝 s)) :
    δ*(1-∑ k ∈ J, c k) ≤ a^2 - 2*a*s + t := by
  have hJ : ∀ᶠ n in atTop, J ⊆ range n := tendsto_finset_range.eventually (eventually_ge_atTop J)
  apply ge_of_tendsto (((hs.const_mul (2*a)).const_sub (a^2)).add_const t)
  filter_upwards [hJ] with n hn
  have h : ∑ k ∈ range n, (2*a*(b k*c k) - b k^2*c k) ≤
      ∑ k ∈ range n, ((a^2-δ)*c k + if k ∈ J then δ*c k else 0) := by
    apply sum_le_sum
    intro k _
    by_cases hk : k ∈ J
    · rw [if_pos hk]
      nlinarith [mul_nonneg (sq_nonneg (a-b k)) (hc k)]
    · rw [if_neg hk]
      nlinarith [mul_le_mul_of_nonneg_right (hg k hk) (hc k)]
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hn,
    ← mul_sum, ← mul_sum, ← mul_sum] at h
  linarith [ht n, mul_le_mul_of_nonneg_left (hm n) (sub_nonneg.mpr ha)]

/-- Equal numbers of row and column vectors imply equal total missing mass.
The diagonal trace error is the difference of two nonnegative terms. -/
lemma matrix_trace {c : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (hb : ∀ k, 0 ≤ b k ∧ b k ≤ M)
    (hcol : ∀ k ∈ J, ∑ j ∈ J, c j k ≤ 1)
    (hrow : ∀ j ∈ J, 0 ≤ f j - ∑ k ∈ J, b k*c j k)
    (hrow' : ∀ j ∈ J, f j - (∑ k ∈ J, b k*c j k) ≤ M * (1-∑ k ∈ J, c j k)) :
    |∑ j ∈ J, (f j - b j)| ≤ M * ∑ j ∈ J, (1-∑ k ∈ J, c j k) := by
  have h₁ := sum_nonneg hrow
  have h₂ := sum_le_sum hrow'
  have h₃ : 0 ≤ ∑ k ∈ J, b k*(1-∑ j ∈ J, c j k) :=
    sum_nonneg fun k hk => mul_nonneg (hb k).1 (sub_nonneg.mpr (hcol k hk))
  have h₄ : ∑ k ∈ J, b k*(1-∑ j ∈ J, c j k) ≤
      ∑ k ∈ J, M*(1-∑ j ∈ J, c j k) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hb k).2 (sub_nonneg.mpr (hcol k hk))
  have he : (∑ j ∈ J, ∑ k ∈ J, b k*c j k) = ∑ k ∈ J, b k*(∑ j ∈ J, c j k) := by
    rw [sum_comm]
    simp only [mul_sum]
  have he' : (∑ k ∈ J, (1-∑ j ∈ J, c j k)) = ∑ j ∈ J, (1-∑ k ∈ J, c j k) := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
  rw [sum_sub_distrib,he] at h₁
  rw [sum_sub_distrib,he,← mul_sum] at h₂
  simp only [mul_sub, mul_one, sum_sub_distrib] at h₃
  rw [← mul_sum,he'] at h₄
  conv_lhs at h₄ => simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [sum_sub_distrib]
  apply abs_le.mpr
  constructor <;> linarith

end Polygon.Capacity

