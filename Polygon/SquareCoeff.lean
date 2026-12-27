import Polygon.SquareModes

/-! Elementary bounds for the Fourier coefficient table of the square.
The first twenty terms of three one-dimensional sums are evaluated over
ℚ. Their tails admit telescoping majorants. -/

noncomputable section
namespace Polygon.Square
open Real Finset

def rowWeight (m i : ℕ) : ℚ :=
  if i%2 = m%2 then ((i:ℚ)/((i:ℚ)^2-m^2))^2 else 0

def colWeight (n j : ℕ) : ℚ :=
  if j%2 = n%2 then 0 else ((j:ℚ)/((j:ℚ)^2-n^2))^2

def diagWeight (m n j : ℕ) : ℚ :=
  if j%2 = n%2 then 0 else
  let b : ℚ := (j:ℚ)^2-n^2
  (32*(m:ℚ)^2*n*j/b^2 - 8*n*j/b)^2

lemma coeff_factor (m n i j : ℕ) :
    (coeff m n i j)^2 = 1024*(m:ℚ)^2*n^2*rowWeight m i*colWeight n j +
      (if i=m then diagWeight m n j else 0) := by
  have he : (i:ℚ)^2-(m:ℚ)^2 = 0 ↔ i=m := by
    rw [sub_eq_zero, sq_eq_sq₀ (by positivity) (by positivity)]
    norm_cast
  by_cases hi : i%2 = m%2
  · by_cases hj : j%2 = n%2
    · simp [coeff,colWeight,diagWeight,hj]
    · by_cases him : i=m
      · subst i
        simp [coeff,rowWeight,colWeight,diagWeight,hj]
      simp only [coeff,rowWeight,colWeight,diagWeight,hi,hj,he,him,ite_true,ite_false,
        eq_self,ne_eq,not_true_eq_false,false_or,div_eq_mul_inv,mul_inv]
      ring
  · have him : i ≠ m := fun h => hi (congrArg (·%2) h)
    simp [coeff,rowWeight,hi,him]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma row_check {m : ℕ} (hm : 0 < m) (hm' : m ≤ 5) :
    sumFirst (rowWeight m) 20 ≤ 1/4 := by
  interval_cases m <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma col_check {n : ℕ} (hn : 0 < n) (hn' : n ≤ 5) :
    sumFirst (colWeight n) 20 ≤ 3/5 := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma diag_check {m n : ℕ} (hm : 0 < m) (hm' : m ≤ 5) (hn : 0 < n) (hn' : n ≤ 5) :
    sumFirst (diagWeight m n) 20 ≤ 60*(m:ℚ)^2*((m:ℚ)+n)^2 := by
  interval_cases m <;> interval_cases n <;> decide +kernel

private lemma tail_recip {n j : ℕ} (hn : n ≤ 5) (hj : 20 < j) :
    ((j:ℝ)/((j:ℝ)^2-n^2))^2 ≤ 2/(j:ℝ)^2 := by
  have hn' : (n:ℝ) ≤ 5 := by exact_mod_cast hn
  have hj' : 20 < (j:ℝ) := by exact_mod_cast hj
  have hn₀ : 0 ≤ (n:ℝ) := by positivity
  have h₁ : 0 < (j:ℝ)^2-n^2 := by nlinarith
  have h₂ : (3/4)*(j:ℝ)^2 ≤ (j:ℝ)^2-n^2 := by nlinarith
  have hj₀ : 0 < (j:ℝ) := by linarith
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (3/4)*(j:ℝ)^2) h₂ 2,sq_nonneg ((j:ℝ)^2)]

lemma row_omitted {m i : ℕ} (hm : m ≤ 5) (hi : 20 < i) :
    (rowWeight m i:ℝ) ≤ 2/(i:ℝ)^2 := by
  unfold rowWeight
  split
  · push_cast
    exact tail_recip hm hi
  · norm_num; positivity

lemma col_omitted {n j : ℕ} (hn : n ≤ 5) (hj : 20 < j) :
    (colWeight n j:ℝ) ≤ 2/(j:ℝ)^2 := by
  unfold colWeight
  split
  · norm_num; positivity
  · push_cast
    exact tail_recip hn hj

lemma diag_omitted {m n j : ℕ} (hm : m ≤ 5) (hn : n ≤ 5) (hj : 20 < j) :
    (diagWeight m n j:ℝ) ≤ 256*(n:ℝ)^2/(j:ℝ)^2 := by
  unfold diagWeight
  split
  · norm_num; positivity
  dsimp only
  push_cast
  let b := (j:ℝ)^2 - n^2
  have hn' : (n:ℝ) ≤ 5 := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ 5 := by exact_mod_cast hm
  have hj' : 20 < (j:ℝ) := by exact_mod_cast hj
  have hn₀ : 0 ≤ (n:ℝ) := by positivity
  have hm₀ : 0 ≤ (m:ℝ) := by positivity
  have hb : 0 < b := by unfold b; nlinarith
  have hm₂ : 4*(m:ℝ)^2 ≤ b := by unfold b; nlinarith
  have h₁ : 32*(m:ℝ)^2*n*j/b^2 ≤ 8*(n:ℝ)*j/b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith only [mul_le_mul_of_nonneg_right hm₂ (by positivity : 0 ≤ (n:ℝ)*j*b)]
  have h₂ : (32*(m:ℝ)^2*n*j/b^2 - 8*(n:ℝ)*j/b)^2 ≤ (8*(n:ℝ)*j/b)^2 := by
    have hpos : 0 ≤ 32*(m:ℝ)^2*n*j/b^2 := by positivity
    nlinarith only [h₁,hpos,mul_nonneg hpos (sub_nonneg.mpr h₁),sq_nonneg (32*(m:ℝ)^2*n*j/b^2)]
  refine h₂.trans ?_
  rw [mul_div_assoc, mul_pow]
  refine (mul_le_mul_of_nonneg_left (tail_recip hn hj) (sq_nonneg (8*(n:ℝ)))).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (n:ℝ)]) (by positivity)

private lemma weight_bound (f : ℕ → ℚ) {A C : ℝ} (hc : 0 ≤ C)
    (hfront : (sumFirst f 20:ℝ) ≤ A)
    (htail : ∀ i, 20 < i → (f i:ℝ) ≤ C/(i:ℝ)^2)
    {N : ℕ} (hN : 20 ≤ N) :
    ∑ i ∈ range N, (f (i+1):ℝ) ≤ A + C/20 := by
  rw [← sumFirst_cast]
  have hh : (sumFirst f N:ℝ) + C/N ≤ A + C/20 := by
    induction N, hN using Nat.le_induction with
    | base =>
      norm_num
      linarith
    | succ k hk ih =>
      have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have h₁ := htail (k+1) (by omega)
      push_cast at h₁
      have h₂ : C/((k:ℝ)+1)^2 + C/((k:ℝ)+1) ≤ C/k := by
        field_simp
        linarith
      rw [sumFirst,Rat.cast_add,Nat.cast_add,Nat.cast_one]
      linarith
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ C/N)).trans hh

lemma row_bound {m N : ℕ} (hm : 0 < m) (hm' : m ≤ 5) (hN : 20 ≤ N) :
    ∑ i ∈ range N, (rowWeight m (i+1):ℝ) ≤ 7/20 := by
  have hf : (sumFirst (rowWeight m) 20:ℝ) ≤ 1/4 := by
    have h : (sumFirst (rowWeight m) 20:ℝ) ≤ (((1/4:ℚ)):ℝ) := Rat.cast_le.mpr (row_check hm hm')
    norm_num at h ⊢
    exact h
  exact (weight_bound (rowWeight m) (by norm_num : (0:ℝ) ≤ 2) hf
    (fun _ => row_omitted hm') hN).trans_eq (by norm_num)

lemma col_bound {n N : ℕ} (hn : 0 < n) (hn' : n ≤ 5) (hN : 20 ≤ N) :
    ∑ j ∈ range N, (colWeight n (j+1):ℝ) ≤ 7/10 := by
  have hf : (sumFirst (colWeight n) 20:ℝ) ≤ 3/5 := by
    have h : (sumFirst (colWeight n) 20:ℝ) ≤ (((3/5:ℚ)):ℝ) := Rat.cast_le.mpr (col_check hn hn')
    norm_num at h ⊢
    exact h
  exact (weight_bound (colWeight n) (by norm_num : (0:ℝ) ≤ 2) hf
    (fun _ => col_omitted hn') hN).trans_eq (by norm_num)

lemma diag_bound {m n N : ℕ} (hm : 0 < m) (hm' : m ≤ 5) (hn : 0 < n)
    (hn' : n ≤ 5) (hN : 20 ≤ N) :
    ∑ j ∈ range N, (diagWeight m n (j+1):ℝ) ≤
      60*(m:ℝ)^2*((m:ℝ)+n)^2 + 256*(n:ℝ)^2/20 := by
  refine weight_bound (diagWeight m n) (by positivity) ?_ (fun _ => diag_omitted hm' hn') hN
  exact_mod_cast diag_check hm hm' hn hn'

lemma col_nonneg (n j : ℕ) : 0 ≤ (colWeight n j : ℝ) := by
  unfold colWeight
  split <;> push_cast <;> positivity

lemma coeff_square (m n i j : ℕ) :
    modeCoeff m n (i,j)^2 =
    1024*(m:ℝ)^2*n^2*(rowWeight m (i+1):ℝ)*(colWeight n (j+1):ℝ) +
      (if i+1=m then (diagWeight m n (j+1):ℝ) else 0) := by
  unfold modeCoeff
  rw [← coeff_cast]
  have h := congrArg (Rat.cast : ℚ → ℝ) (coeff_factor m n (i+1) (j+1))
  push_cast at h
  simpa only [apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_zero] using h

lemma coeff_rectangle {m n N : ℕ} (hm : 0 < m) (hm' : m ≤ 5) (hN : 20 ≤ N) :
    ∑ k ∈ range N ×ˢ range N, modeCoeff m n k^2 =
    1024*(m:ℝ)^2*n^2 * (∑ i ∈ range N, (rowWeight m (i+1):ℝ)) *
    (∑ j ∈ range N, (colWeight n (j+1):ℝ)) +
    ∑ j ∈ range N, (diagWeight m n (j+1):ℝ) := by
  rw [sum_product]
  simp_rw [coeff_square, sum_add_distrib]
  congr 1
  · simp_rw [← mul_sum]
    rw [← sum_mul,← mul_sum]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    have he (i : ℕ) : i+1=m ↔ i=m-1 := by omega
    have hx : m-1 ∈ range N := mem_range.mpr (by omega)
    simp [he,hx]

end Polygon.Square
