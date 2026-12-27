import Polygon.Basic

/-! # A difference estimate for the diagonal of a positive semigroup

Only midpoint convexity, nonnegativity and a bound away from time zero
are needed. Summing backward differences avoids assuming differentiability
or any a priori information about the infinitesimal generator. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Real

variable {d : ℝ → ℝ}

lemma backward_bound (hm : ∀ u > 0, ∀ v > 0, 2 * d (u+v) ≤ d (2*u) + d (2*v))
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (n : ℕ) (hn : n*h ≤ t) :
    (n : ℝ) * (d (2*t) - d (2*t+h)) ≤ d (2*t-n*h) - d (2*t) := by
  have step (j : ℕ) (hj : j*h ≤ t) :
      d (2*t) - d (2*t+h) ≤ d (2*t-j*h) - d (2*t-j*h+h) := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast at hj ⊢
      have hl : 0 < (2*t-(j+1)*h)/2 := by linarith
      have hr : 0 < (2*t-(j+1)*h)/2+h := by linarith
      have he := hm _ hl _ hr
      rw [show (2*t-(j+1)*h)/2 + ((2*t-(j+1)*h)/2+h) = 2*t-j*h by ring,
        show 2*((2*t-(j+1)*h)/2) = 2*t-(j+1)*h by ring,
        show 2*((2*t-(j+1)*h)/2+h) = 2*t-j*h+h by ring] at he
      rw [show 2*t-(j+1)*h+h = 2*t-j*h by ring]
      linarith [ih (by linarith)]
  induction n with
  | zero => simp
  | succ n ih =>
    have he := step (n+1) hn
    push_cast at he hn ⊢
    rw [show 2*t-(n+1)*h+h = 2*t-n*h by ring] at he
    linarith [ih (by linarith)]

lemma diagonal_slope (hm : ∀ u > 0, ∀ v > 0, 2 * d (u+v) ≤ d (2*u) + d (2*v))
    {a M t h : ℝ} (ha : 0 < a) (ht : a ≤ t) (hh : 0 < h) (hh' : h ≤ a/2)
    (hb : ∀ s, a ≤ s → 0 ≤ d s ∧ d s ≤ M) :
    d (2*t) - d (2*t+h) ≤ (2*M/a)*h := by
  let n := ⌊a/h⌋₊
  have hn : (n:ℝ)*h ≤ a := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have hn' : a < ((n:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have h₁ := backward_bound hm (ha.trans_le ht) hh n (hn.trans ht)
  have h₂ := (hb (2*t-n*h) (by linarith)).2
  have h₃ := (hb (2*t) (by linarith)).1
  have h₄ := (hb a le_rfl).1.trans (hb a le_rfl).2
  have hp : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*h) hh.le
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ M := by linarith
    _ ≤ (n:ℝ)*((2*M/a)*h) := by
      rw [div_mul_eq_mul_div,mul_div_assoc',le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left (show a ≤ 2*((n:ℝ)*h) by linarith) h₄]

end Polygon.CornerRate.Kernel
