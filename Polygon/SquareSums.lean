import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact checks of the five finite truncations in Section 7. No floating-point
arithmetic and no native evaluation are used. -/
namespace Polygon.Square

def coeff (m n i j : ℕ) : ℚ :=
  if i%2 ≠ m%2 ∨ j%2 = n%2 then 0 else
  let a : ℚ := (i:ℚ)^2 - (m:ℚ)^2
  let b : ℚ := (j:ℚ)^2 - (n:ℚ)^2
  if a = 0 then 32 * (m:ℚ)^2 * n * j / b^2 - 8 * n * j / b
  else -32 * m * n * i * j / (a*b)

def term (cross : Bool) (m n i j : ℕ) : ℚ :=
  let gap : ℚ := (i:ℚ)^2 + (j:ℚ)^2 - ((m:ℚ)^2 + (n:ℚ)^2)
  if gap = 0 then 0 else
  coeff m n i j * (if cross then coeff m n j i else coeff m n i j) / gap

def sumFirst (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumFirst f n + f (n+1)

def trunc (cross : Bool) (m n : ℕ) : ℚ :=
  sumFirst (fun i => sumFirst (term cross m n i) 20) 20

def evenSum (m n : ℕ) := trunc false n m - trunc false m n
def oddSum (m n : ℕ) := trunc true n m + trunc true m n

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem even13 : 1108 ≤ evenSum 1 3 ∧ evenSum 1 3 < 1109 := by decide +kernel
theorem even24 : -2249 ≤ evenSum 2 4 ∧ evenSum 2 4 < -2248 := by decide +kernel
theorem even15 : 10548 ≤ evenSum 1 5 ∧ evenSum 1 5 < 10549 := by decide +kernel
theorem odd12 : 141 ≤ oddSum 1 2 ∧ oddSum 1 2 < 142 := by decide +kernel
theorem odd14 : 749 ≤ oddSum 1 4 ∧ oddSum 1 4 < 750 := by decide +kernel

end Polygon.Square
