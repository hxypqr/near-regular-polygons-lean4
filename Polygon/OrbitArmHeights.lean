import Polygon.OrbitArmMargins

/-! # Exact height split between the two groups of chord rows -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n : ℕ}

def bigZ (n : ℕ) := w n 1 + w n 3 + w n 5 + w n 3
def littleZ (n : ℕ) := w n 1 + w n 3
def chordX (n : ℕ) (l : ℝ) := l * (bigZ n + littleZ n)
def defect (n : ℕ) (l : ℝ) := 2*co n 1 / chordX n l

lemma little_eq (n : ℕ) : littleZ n = 2*co n 1*w n 2 := by
  rw [littleZ,add_comm]
  exact w_shift n 1

lemma big_eq (n : ℕ) : bigZ n = (2*co n 1)^2*w n 3 := by
  have h : w n 4+w n 2 = 2*co n 1*w n 3 := w_shift n 2
  have hi : w n 3+w n 1 = 2*co n 1*w n 2 := w_shift n 1
  have hj : w n 5+w n 3 = 2*co n 1*w n 4 := w_shift n 3
  unfold bigZ
  linear_combination hi + hj + 2*co n 1*h

lemma height_sum (n : ℕ) : bigZ n + littleZ n = (2*co n 1)^3*w n 2 := by
  have hl : littleZ n = (2*co n 1)^2*w n 1 := by
    rw [little_eq,w_double];ring
  rw [big_eq,hl,← mul_add,add_comm (w n 3)]
  change (2*co n 1)^2*littleZ n = _
  rw [little_eq]
  ring

lemma big_pos (hn : 5 ≤ n) : 0 < bigZ n := by
  have ht := (base hn).2.2
  have hw : 0 < w n 3 := width_pos (by decide) (by omega)
  rw [big_eq]
  positivity

lemma little_pos (hn : 5 ≤ n) : 0 < littleZ n := by
  rw [little_eq]
  exact mul_pos (mul_pos (by norm_num) (base hn).2.2) (base hn).2.1

theorem height_split (hn : 5 ≤ n) {l : ℝ} (hl : 0 < l) :
    0 < defect n l ∧ defect n l * (l*bigZ n) = thetaG n ∧
    defect n l * (l*(bigZ n+littleZ n)) = 2*co n 1 := by
  have hp := mul_pos hl (add_pos (big_pos hn) (little_pos hn))
  have hc := (base hn).2.2
  have hs := (base hn).2.1
  rw [defect,chordX]
  refine ⟨div_pos (by positivity) hp,?_,div_mul_cancel₀ _ hp.ne'⟩
  rw [height_sum,big_eq,thetaG]
  field_simp

end Polygon.Transfer.Shear.Core.Arms
