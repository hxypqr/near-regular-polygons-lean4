import Polygon.SquareBounds

/-! The Fourier indices in Section 7 start at one. We represent the
mode (i,j) by (i-1,j-1) so that the tail has an unrestricted countable
index type. -/

noncomputable section
namespace Polygon.Square
open Real Finset

abbrev Mode := ℕ × ℕ

def firstVariation (m n i j : ℕ) : ℝ :=
  if i%2 ≠ m%2 ∨ j%2 = n%2 then 0 else
  let a : ℝ := (i:ℝ)^2 - (m:ℝ)^2
  let b : ℝ := (j:ℝ)^2 - (n:ℝ)^2
  if a = 0 then 32 * (m:ℝ)^2 * n * j / b^2 - 8 * n * j / b
  else -32 * m * n * i * j / (a*b)

def modeCoeff (m n : ℕ) (k : Mode) : ℝ :=
  firstVariation m n (k.1+1) (k.2+1)

def energy (m n : ℕ) : ℝ := (m:ℝ)^2 + (n:ℝ)^2

def modeGap (m n : ℕ) (k : Mode) : ℝ :=
  energy (k.1+1) (k.2+1) - energy m n

def partner (cross : Bool) (k : Mode) : Mode := if cross then k.swap else k

/-- Terms at resonance vanish by the zero denominator convention. -/
def summand (cross : Bool) (m n : ℕ) (k : Mode) : ℝ :=
  modeCoeff m n k * modeCoeff m n (partner cross k) / modeGap m n k

def block : Finset Mode := range 20 ×ˢ range 20

lemma coeff_cast (m n i j : ℕ) : (coeff m n i j : ℝ) = firstVariation m n i j := by
  have he : (i:ℚ)^2-(m:ℚ)^2 = 0 ↔ (i:ℝ)^2-(m:ℝ)^2 = 0 := by
    rw [sub_eq_zero,sub_eq_zero]
    norm_cast
  unfold coeff firstVariation
  dsimp only
  simp only [he]
  split_ifs <;> norm_cast

lemma term_cast (cross : Bool) (m n i j : ℕ) :
    (term cross m n (i+1) (j+1) : ℝ) = summand cross m n (i,j) := by
  have he : (((i+1:ℕ):ℚ)^2+((j+1:ℕ):ℚ)^2 - ((m:ℚ)^2+(n:ℚ)^2) = 0) ↔
      modeGap m n (i,j) = 0 := by
    unfold modeGap energy
    rw [sub_eq_zero,sub_eq_zero]
    norm_cast
  unfold term
  dsimp only
  simp only [he]
  by_cases h : modeGap m n (i,j) = 0
  · simp [summand,h]
  rw [if_neg h]
  cases cross <;> simp [summand,modeCoeff,partner,modeGap,energy,coeff_cast]

lemma sumFirst_cast (f : ℕ → ℚ) (N : ℕ) :
    (sumFirst f N : ℝ) = ∑ i ∈ range N, (f (i+1) : ℝ) := by
  induction N with
  | zero => simp [sumFirst]
  | succ N ih => rw [sumFirst,Rat.cast_add,ih,sum_range_succ]

theorem trunc_cast (cross : Bool) (m n : ℕ) :
    (trunc cross m n : ℝ) = ∑ k ∈ block, summand cross m n k := by
  unfold trunc block
  rw [sum_product]
  simp_rw [sumFirst_cast,term_cast]

lemma outside_energy {k : Mode} (hk : k ∉ block) :
    442 ≤ energy (k.1+1) (k.2+1) := by
  have hh : 20 ≤ k.1 ∨ 20 ≤ k.2 := by
    simp only [block,mem_product,mem_range] at hk
    omega
  unfold energy
  have hp : 1 ≤ ((k.1+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  have hq : 1 ≤ ((k.2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  rcases hh with h|h
  · have hp' : 21 ≤ ((k.1+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ h
    nlinarith
  · have hq' : 21 ≤ ((k.2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ h
    nlinarith

end Polygon.Square
