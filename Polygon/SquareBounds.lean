import Mathlib
import Polygon.SquareSums

/-! A rational interval certificate for the two blocks of the square
splitting matrix. The tail input is separate from the exact finite sums. -/
noncomputable section
namespace Polygon.Square
open Real

def evenCenter (m n : ℝ) (z q : ℝ) :=
  -1/6 + (m^2+n^2)/(2*m^2*n^2) * q + 1/(4*(n^2-m^2)) * (z*q^2)

def evenTail (m n : ℝ) :=
  (m^2+n^2)*(m+n)^2 / ((n^2-m^2)*(442-(m^2+n^2)))

def off (m n : ℝ) := -32 * m^2*n^2/(n^2-m^2)^2

def oddCenter (m n : ℝ) (z q : ℝ) :=
  -2 + (32*(m^2+n^2)/(n^2-m^2)^2)*q - (z*q)/off m n

def oddTail (m n : ℝ) :=
  4*π^2*(m^2+n^2)*(m+n)^2 / (|off m n| *(442-(m^2+n^2)))

def EvenEstimate (m n : ℕ) (r : ℝ) :=
  |r - evenCenter m n (evenSum m n) (1/π^2)| ≤ evenTail m n

def OddEstimate (m n : ℕ) (r : ℝ) :=
  |r - oddCenter m n (oddSum m n) (1/π^2)| ≤ oddTail m n

private theorem bounds : 9 < π^2 ∧ π^2 < 10 ∧ 1/10 < 1/π^2 ∧ 1/π^2 < 1/9 := by
  have h : 9 < π^2 := by nlinarith [pi_gt_three]
  have h' : π^2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  exact ⟨h,h', one_div_lt_one_div_of_lt (by positivity) h',
    one_div_lt_one_div_of_lt (by norm_num) h⟩

private theorem sandwich {a b z q : ℝ} (h : a ≤ z ∧ z < b) (ha : 0 ≤ a)
    (hq : 1/10 < q ∧ q < 1/9) :
    a*(1/10)^2 ≤ z*q^2 ∧ z*q^2 ≤ b*(1/9)^2 ∧ a*(1/10) ≤ z*q ∧ z*q ≤ b*(1/9) := by
  have hz := ha.trans h.1
  have hp : 0 < q := lt_trans (by norm_num) hq.1
  exact ⟨mul_le_mul h.1 (pow_le_pow_left₀ (by norm_num) hq.1.le 2) (by norm_num) hz,
    mul_le_mul h.2.le (pow_le_pow_left₀ hp.le hq.2.le 2) (by positivity) (hz.trans h.2.le),
    mul_le_mul h.1 hq.1.le (by norm_num) hz,
    mul_le_mul h.2.le hq.2.le hp.le (hz.trans h.2.le)⟩

theorem intervals {a b c u v : ℝ} (ha : EvenEstimate 1 3 a)
    (hb : EvenEstimate 2 4 b) (hc : EvenEstimate 1 5 c)
    (hu : OddEstimate 1 2 u) (hv : OddEstimate 1 4 v) :
    (0 < a ∧ a < 1/2) ∧ (-1 < b ∧ b < 0) ∧ (1/2 < c ∧ c < 3/2) ∧
    (0 < u ∧ u < 2) ∧ (10 < v ∧ v < 60) := by
  have hq := bounds.2.2
  have hπ := bounds.2.1
  have h₁ : (1108:ℝ) ≤ evenSum 1 3 ∧ (evenSum 1 3:ℝ) < 1109 := by exact_mod_cast even13
  have h₂ : (-2249:ℝ) ≤ evenSum 2 4 ∧ (evenSum 2 4:ℝ) < -2248 := by exact_mod_cast even24
  have h₃ : (10548:ℝ) ≤ evenSum 1 5 ∧ (evenSum 1 5:ℝ) < 10549 := by exact_mod_cast even15
  have h₄ : (141:ℝ) ≤ oddSum 1 2 ∧ (oddSum 1 2:ℝ) < 142 := by exact_mod_cast odd12
  have h₅ : (749:ℝ) ≤ oddSum 1 4 ∧ (oddSum 1 4:ℝ) < 750 := by exact_mod_cast odd14
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have he := sandwich h₁ (by norm_num) hq
    norm_num [EvenEstimate, evenCenter, evenTail, abs_le] at ha hq he
    constructor <;> linarith only [ha, hq, he]
  · have hh : (2248:ℝ) ≤ -(evenSum 2 4:ℝ) ∧ -(evenSum 2 4:ℝ) < 2250 := by
      constructor <;> linarith only [h₂]
    have he := sandwich hh (by norm_num) hq
    norm_num [EvenEstimate, evenCenter, evenTail, abs_le] at hb hq he
    constructor <;> linarith only [hb, hq, he]
  · have he := sandwich h₃ (by norm_num) hq
    norm_num [EvenEstimate, evenCenter, evenTail, abs_le] at hc hq he
    constructor <;> linarith only [hc, hq, he]
  · have he := sandwich h₄ (by norm_num) hq
    norm_num [OddEstimate, oddCenter, oddTail, off, abs_le] at hu hq he
    constructor <;> linarith only [hu, hq, hπ, he]
  · have he := sandwich h₅ (by norm_num) hq
    norm_num [OddEstimate, oddCenter, oddTail, off, abs_le] at hv hq he
    constructor <;> linarith only [hv, hq, hπ, he]

end Polygon.Square
