import Polygon.OrbitHexSample

/-! # Prime and square-root checks for the fourteen hexagonal samples

A binary tree keeps the proof of trial division at logarithmic
recursion depth. All Boolean evaluations are kernel checked. -/
namespace Polygon
namespace Hexagon

def parameters : Fin 14 → ℕ := ![17,24,45,50,56,69,71,73,84,89,104,111,119,126]

def rootsMod : Fin 14 → ℕ := ![1910,4180,1243,1077,3620,1908,4131,4499,2503,3959,4216,2367,3297,1016]

def checkFactors (p b : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (b < a) || !(p % a == 0)
  | d+1, a => decide (b < a) ||
      (checkFactors p b d a && checkFactors p b d (a + 2^d))

theorem check_sound {p b d a m : ℕ} (h : checkFactors p b d a = true)
    (h₁ : a ≤ m) (h₂ : m < a + 2^d) (hm : m ≤ b) : ¬m ∣ p := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at h₂
    have ha : m = a := by omega
    subst a
    simp [checkFactors,not_lt.mpr hm] at h
    exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  | succ d ih =>
    simp only [checkFactors,decide_eq_false (not_lt.mpr (h₁.trans hm)),Bool.false_or,
      Bool.and_eq_true] at h
    rw [pow_succ] at h₂
    by_cases hw : m < a + 2^d
    · exact ih h.1 h₁ hw
    · exact ih h.2 (by omega) (by omega)

lemma prime_of_check {b : ℕ} (hb : 0 < b) (hu : b ≤ 126)
    (hc : checkFactors (radicand b) (36*b) 13 2 = true) : Nat.Prime (radicand b) := by
  have hs : Nat.sqrt (radicand b) < 36*b+1 := by
    rw [Nat.sqrt_lt]
    unfold radicand
    nlinarith
  refine Nat.prime_def_le_sqrt.mpr ⟨by unfold radicand; omega,?_⟩
  intro m hm hl
  exact check_sound hc hm (by norm_num; omega) (by omega)

set_option maxHeartbeats 2400000 in
theorem prime_samples (i : Fin 14) : Nat.Prime (radicand (parameters i)) := by
  apply prime_of_check
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide +kernel

theorem large_samples (i : Fin 14) : 3 < radicand (parameters i) := by
  fin_cases i <;> decide

theorem distinct_samples (i j : Fin 14) :
    radicand (parameters i) = radicand (parameters j) → i = j := by
  have h : ∀ a b : Fin 14, radicand (parameters a) = radicand (parameters b) → a = b := by
    decide +kernel
  exact h i j

theorem roots_correct (i : Fin 14) :
    0 < rootsMod i ∧ 2 * rootsMod i < 10009 ∧
      (rootsMod i)^2 % 10009 = radicand (parameters i) % 10009 := by
  fin_cases i <;> decide

end Hexagon
end Polygon
