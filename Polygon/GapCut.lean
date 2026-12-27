import Polygon.SpectralGrowth

/-! # Uniform gaps for Taylor estimates on the spectral tail

A cutoff just after an arbitrary cluster need not have a uniform
distance to the next cluster. The linear min–max bound supplies a
cofinal family of uniformly separated levels. -/
noncomputable section
namespace Polygon
open Filter Topology Real

lemma next_gap (K : Body) (i : ℕ) :
    ∃ j : ℕ, i ≤ j ∧ eigen K j + spectralSlope K / 2 ≤ eigen K (j+1) := by
  have hc := spectralSlope_pos K
  by_contra! h
  have step (k : ℕ) : eigen K (i+k) ≤ eigen K i + k*(spectralSlope K/2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := h (i+k) (by omega)
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (eigen K i / (spectralSlope K/2))
  have hl := eigen_linear K (i+k)
  rw [Nat.cast_add] at hl
  linarith only [(div_lt_iff₀ (half_pos hc)).mp hk, step k,hl,hc,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hc.le]

def gapIndex (K : Body) (i : ℕ) := (next_gap K i).choose
def gapCutoff (K : Body) (i : ℕ) := gapIndex K i + 1
def gapRadius (K : Body) := spectralSlope K / 4
def gapHeight (K : Body) (i : ℕ) := eigen K (gapIndex K i) + gapRadius K

lemma gapRadius_pos (K : Body) : 0 < gapRadius K := div_pos (spectralSlope_pos K) (by norm_num)

theorem gapCutoff_cofinal (K : Body) : Tendsto (gapCutoff K) atTop atTop :=
  tendsto_atTop_mono (fun i => Nat.le_succ_of_le (next_gap K i).choose_spec.1) tendsto_id

theorem gapHeight_cofinal (K : Body) : Tendsto (gapHeight K) atTop atTop := by
  refine tendsto_atTop_mono ?_ (eigen_diverges K)
  intro i
  exact (eigen_ordered K (next_gap K i).choose_spec.1).trans
    (le_add_of_nonneg_right (gapRadius_pos K).le)

theorem separated_cut (K : Body) (i j : ℕ) :
    (j < gapCutoff K i → eigen K j ≤ gapHeight K i - gapRadius K) ∧
    (gapCutoff K i ≤ j → gapHeight K i + gapRadius K ≤ eigen K j) := by
  constructor
  · intro h
    rw [gapHeight,add_sub_cancel_right]
    exact eigen_ordered K (Nat.le_of_lt_succ h)
  · intro h
    have hl : eigen K (gapIndex K i) + spectralSlope K / 2 ≤ eigen K (gapCutoff K i) :=
      (next_gap K i).choose_spec.2
    rw [gapHeight,gapRadius]
    linarith only [hl,eigen_ordered K h]

theorem gapCutoff_iff (K : Body) (i j : ℕ) : j < gapCutoff K i ↔ eigen K j ≤ gapHeight K i := by
  have h := separated_cut K i j
  have hp := gapRadius_pos K
  constructor
  · intro hj
    linarith [h.1 hj]
  · intro hj
    exact lt_of_not_ge fun hu => by linarith [h.2 hu]

theorem gapHeight_dist (K : Body) (i j : ℕ) :
    gapRadius K ≤ |gapHeight K i - eigen K j| := by
  have h := separated_cut K i j
  rcases lt_or_ge j (gapCutoff K i) with h₁|h₁
  · exact le_trans (by linarith [h.1 h₁]) (le_abs_self _)
  · exact le_trans (by linarith [h.2 h₁]) (neg_le_abs _)

theorem gap_zero (K : Body) (j : ℕ) : gapRadius K ≤ |0 - eigen K j| := by
  rw [zero_sub,abs_neg,abs_of_nonneg (eigen_nonneg K j),gapRadius]
  have hh := eigen_linear K 0
  rw [Nat.cast_zero,zero_add,mul_one] at hh
  linarith only [hh,spectralSlope_pos K,eigen_ordered K (Nat.zero_le j)]

end Polygon
