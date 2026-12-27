import Polygon.SquareCoeff

/-!
# Absolute convergence and square doublet enclosures

The only analytic input here is the individual bound on the squared
Fourier coefficients of each first variation. The diagonal and mixed
series use the same bound, since transposition preserves the modes.
-/

noncomputable section
namespace Polygon.Square
open Real Finset

def coeffBudget (m n : ℕ) : ℝ := (2*π^2*m*((m:ℝ)+n))^2

def ParsevalBound (m n : ℕ) : Prop :=
  ∀ s : Finset Mode, ∑ k ∈ s, modeCoeff m n k ^ 2 ≤ coeffBudget m n

variable {m n : ℕ}

private lemma numeric_budget (hm : 0 < m) (n : ℕ) :
    1024*(m:ℝ)^2*n^2*(7/20)*(7/10) +
      (60*(m:ℝ)^2*((m:ℝ)+n)^2 + 256*(n:ℝ)^2/20) ≤ coeffBudget m n := by
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 324 ≤ 4*π^4 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 4]
  have h₁ : (n:ℝ)^2 ≤ (m:ℝ)^2*n^2 := by
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hm₁ 2) (sq_nonneg (n:ℝ))
  have h₂ : (m:ℝ)^2*n^2 ≤ (m:ℝ)^2*((m:ℝ)+n)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_left (by positivity)) 2) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (m:ℝ)^2*((m:ℝ)+n)^2)
  unfold coeffBudget
  linarith only [h₁,h₂,h₃,sq_nonneg (n:ℝ)]

/-- A direct proof of the Parseval bound for all modes needed here.
No completeness theorem for the sine basis is required. -/
theorem parseval_small (hm : 0 < m) (hm' : m ≤ 5) (hn : 0 < n) (hn' : n ≤ 5) :
    ParsevalBound m n := by
  intro s
  obtain ⟨N',hN'⟩ := exists_nat_subset_range (s.image Prod.fst ∪ s.image Prod.snd)
  let N := max 20 N'
  have hN : 20 ≤ N := le_max_left _ _
  have hinc : s ⊆ range N ×ˢ range N := by
    intro k hk
    have hx := hN' (mem_union_left _ (mem_image_of_mem Prod.fst hk))
    have hy := hN' (mem_union_right _ (mem_image_of_mem Prod.snd hk))
    have hle := range_mono (le_max_right 20 N')
    exact mem_product.mpr ⟨hle hx,hle hy⟩
  refine (sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [coeff_rectangle hm hm' hN]
  refine le_trans (add_le_add ?_ (diag_bound hm hm' hn hn' hN)) (numeric_budget hm n)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (row_bound hm hm' hN) (by positivity))
    (col_bound hn hn' hN) (sum_nonneg (fun _ _ => col_nonneg _ _)) (by positivity)

lemma ParsevalBound.of_tsum (hs : Summable (fun k => modeCoeff m n k ^ 2))
    (hb : ∑' k, modeCoeff m n k ^ 2 ≤ coeffBudget m n) :
    ParsevalBound m n :=
  fun s => (hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hb

lemma ParsevalBound.partner_sum (hb : ParsevalBound m n) (cross : Bool) (s : Finset Mode) :
    ∑ k ∈ s, modeCoeff m n (partner cross k)^2 ≤ coeffBudget m n := by
  cases cross
  · exact hb s
  · have h := hb (s.map (Equiv.prodComm ℕ ℕ).toEmbedding)
    rw [sum_map] at h
    exact h

def omitted (cross : Bool) (m n : ℕ) (k : Mode) : ℝ :=
  if k ∈ block then 0 else summand cross m n k

lemma outside_bound (hS : energy m n < 442) (cross : Bool) (k : Mode) :
    ‖omitted cross m n k‖ ≤
    (modeCoeff m n k^2 + modeCoeff m n (partner cross k)^2)/(2*(442-energy m n)) := by
  have hp : 0 < 442-energy m n := sub_pos.mpr hS
  by_cases hk : k ∈ block
  · rw [omitted,if_pos hk,norm_zero]
    positivity
  have hg : 442-energy m n ≤ modeGap m n k :=
    sub_le_sub (outside_energy hk) le_rfl
  have hgap := hp.trans_le hg
  rw [omitted,if_neg hk,summand,Real.norm_eq_abs,abs_div,abs_of_pos hgap,abs_mul]
  refine (div_le_div_of_nonneg_left (by positivity) hp hg).trans ?_
  rw [← div_div, div_le_div_iff_of_pos_right hp]
  have h := sq_nonneg (|modeCoeff m n k| - |modeCoeff m n (partner cross k)|)
  rw [sub_sq,sq_abs,sq_abs] at h
  linarith

lemma finite_tail_bound (hS : energy m n < 442) (hb : ParsevalBound m n)
    (cross : Bool) (s : Finset Mode) :
    ∑ k ∈ s, ‖omitted cross m n k‖ ≤ coeffBudget m n / (442-energy m n) := by
  have hp : 0 < 442-energy m n := sub_pos.mpr hS
  refine (sum_le_sum (fun k _ => outside_bound hS cross k)).trans ?_
  rw [← sum_div, sum_add_distrib, ← div_div,div_le_div_iff_of_pos_right hp]
  linarith only [hb s,hb.partner_sum cross s]

/-- Both series converge absolutely, and their exact finite truncations
are controlled by the gap to the first omitted energy level. -/
theorem series_tail (hS : energy m n < 442) (hb : ParsevalBound m n) (cross : Bool) :
    Summable (summand cross m n) ∧
    |(∑' k, summand cross m n k) - (trunc cross m n : ℝ)| ≤
      coeffBudget m n / (442-energy m n) := by
  let F := fun k => if k ∈ block then summand cross m n k else 0
  have hz : ∀ k ∉ block, F k = 0 := by intro k hk; simp [F,hk]
  have hs : Summable F := summable_of_ne_finset_zero hz
  have ht : (∑' k, F k) = (trunc cross m n : ℝ) := by
    rw [tsum_eq_sum hz,trunc_cast]
    apply sum_congr rfl
    intro k hk
    simp [F,hk]
  have ho : Summable (fun k => ‖omitted cross m n k‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) (finite_tail_bound hS hb cross)
  have hsum : HasSum (summand cross m n) ((∑' k, F k) + ∑' k, omitted cross m n k) := by
    apply (hs.hasSum.add ho.of_norm.hasSum).congr_fun
    intro k
    by_cases hk : k ∈ block <;> simp [F,omitted,hk]
  refine ⟨hsum.summable,?_⟩
  rw [hsum.tsum_eq,ht,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ho).trans (ho.tsum_le_of_sum_le (finite_tail_bound hS hb cross))

/-- Diagonal and crossed resolvent sums, respectively. -/
def Y (m n : ℕ) := ∑' k, summand false m n k
def X (m n : ℕ) := ∑' k, summand true m n k

/-- Stretching ratio from the second variation of an even doublet. -/
def evenRatio (m n : ℕ) :=
  -1/6 + energy m n / (2*(m:ℝ)^2*n^2*π^2) +
    (Y n m - Y m n) / (4*((n:ℝ)^2-m^2)*π^4)

/-- Shearing ratio from the mixed second variation of an odd doublet. -/
def oddRatio (m n : ℕ) :=
  -2 + (1/π^2) * (32*energy m n/((n:ℝ)^2-m^2)^2 - (X m n+X n m)/off m n)

lemma combined_budget (m n : ℕ) :
    coeffBudget m n + coeffBudget n m = 4*π^4*energy m n*((m:ℝ)+n)^2 := by
  unfold coeffBudget energy
  ring

lemma energy_comm (m n : ℕ) : energy m n = energy n m := add_comm _ _

lemma stretch_pos (hmn : m < n) : 0 < (n:ℝ)^2-m^2 :=
  sub_pos.mpr (pow_lt_pow_left₀ (by exact_mod_cast hmn) (by positivity) (by norm_num))

lemma off_ne (hm : 0 < m) (hmn : m < n) : off m n ≠ 0 := by
  have hn := hm.trans hmn
  have hp := stretch_pos hmn
  unfold off
  exact div_ne_zero (by positivity) (by positivity)

theorem even_estimate (hmn : m < n) (hS : energy m n < 442)
    (hb : ParsevalBound m n) (hb' : ParsevalBound n m) :
    EvenEstimate m n (evenRatio m n) := by
  have hS' : energy n m < 442 := by rwa [energy_comm]
  have h₁ := (series_tail hS hb false).2
  have h₂ := (series_tail hS' hb' false).2
  rw [energy_comm n m] at h₂
  have hY : |(Y n m - Y m n) - (evenSum m n : ℝ)| ≤
      4*π^4*energy m n*((m:ℝ)+n)^2 / (442-energy m n) := by
    rw [evenSum,Rat.cast_sub,show Y n m - Y m n -
        ((trunc false n m:ℝ) - (trunc false m n:ℝ)) =
        (Y n m - (trunc false n m:ℝ)) - (Y m n - (trunc false m n:ℝ)) by ring]
    refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
    rw [← add_div,add_comm,combined_budget]
  have hp := stretch_pos hmn
  have he : evenRatio m n - evenCenter m n (evenSum m n) (1/π^2) =
      ((Y n m-Y m n) - (evenSum m n:ℝ)) / (4*((n:ℝ)^2-m^2)*π^4) := by
    unfold evenRatio evenCenter energy
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [EvenEstimate,he,abs_div,abs_of_pos (by positivity : 0 < 4*((n:ℝ)^2-m^2)*π^4)]
  refine (div_le_div_of_nonneg_right hY (by positivity)).trans_eq ?_
  have hgap := sub_pos.mpr hS
  change _ = energy m n * ((m:ℝ)+n)^2 / (((n:ℝ)^2-m^2)*(442-energy m n))
  field_simp

theorem odd_estimate (hm : 0 < m) (hmn : m < n) (hS : energy m n < 442)
    (hb : ParsevalBound m n) (hb' : ParsevalBound n m) :
    OddEstimate m n (oddRatio m n) := by
  have hS' : energy n m < 442 := by rwa [energy_comm]
  have h₁ := (series_tail hS hb true).2
  have h₂ := (series_tail hS' hb' true).2
  rw [energy_comm n m] at h₂
  have hX : |(X m n + X n m) - (oddSum m n : ℝ)| ≤
      4*π^4*energy m n*((m:ℝ)+n)^2 / (442-energy m n) := by
    rw [oddSum,Rat.cast_add,show X m n + X n m -
        ((trunc true n m:ℝ) + (trunc true m n:ℝ)) =
        (X m n - (trunc true m n:ℝ)) + (X n m - (trunc true n m:ℝ)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [← add_div,combined_budget]
  have hp := abs_pos.mpr (off_ne hm hmn)
  have he : oddRatio m n - oddCenter m n (oddSum m n) (1/π^2) =
      -((X m n+X n m) - (oddSum m n:ℝ)) / (π^2*off m n) := by
    unfold oddRatio oddCenter energy
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [OddEstimate,he,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < π^2)]
  refine (div_le_div_of_nonneg_right hX (by positivity)).trans_eq ?_
  have hgap := sub_pos.mpr hS
  change _ = 4*π^2*energy m n * ((m:ℝ)+n)^2 / (|off m n| *(442-energy m n))
  field_simp

lemma small_energy (hm : m ≤ 5) (hn : n ≤ 5) : energy m n < 442 := by
  have hm' : (m:ℝ) ≤ 5 := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ 5 := by exact_mod_cast hn
  unfold energy
  nlinarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]

theorem small_even (hm : 0 < m) (hmn : m < n) (hn : n ≤ 5) :
    EvenEstimate m n (evenRatio m n) := by
  have hm' := hmn.le.trans hn
  exact even_estimate hmn (small_energy hm' hn) (parseval_small hm hm' (hm.trans hmn) hn)
    (parseval_small (hm.trans hmn) hn hm hm')

theorem small_odd (hm : 0 < m) (hmn : m < n) (hn : n ≤ 5) :
    OddEstimate m n (oddRatio m n) := by
  have hm' := hmn.le.trans hn
  exact odd_estimate hm hmn (small_energy hm' hn) (parseval_small hm hm' (hm.trans hmn) hn)
    (parseval_small (hm.trans hmn) hn hm hm')

theorem ratio_intervals :
    (0 < evenRatio 1 3 ∧ evenRatio 1 3 < 1/2) ∧
    (-1 < evenRatio 2 4 ∧ evenRatio 2 4 < 0) ∧
    (1/2 < evenRatio 1 5 ∧ evenRatio 1 5 < 3/2) ∧
    (0 < oddRatio 1 2 ∧ oddRatio 1 2 < 2) ∧
    (10 < oddRatio 1 4 ∧ oddRatio 1 4 < 60) :=
  intervals (small_even (by decide) (by decide) (by decide))
    (small_even (by decide) (by decide) (by decide))
    (small_even (by decide) (by decide) (by decide))
    (small_odd (by decide) (by decide) (by decide))
    (small_odd (by decide) (by decide) (by decide))

end Polygon.Square
