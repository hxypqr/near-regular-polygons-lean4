import Polygon.MirrorTrig

/-! The arithmetic of the angular grid and the two reflection centers. -/
noncomputable section
namespace Polygon.Mirror

open Real

/-- The specialized radius and its corresponding pair of first harmonics. -/
def radius (θ τ : ℝ) := sin θ / sin (θ + τ)

def pair (θ S a b τ : ℝ) := a * cos τ + b * sin τ + 2 * S * radius θ τ

/-- Multiplication by the sine denominator leaves harmonics of order at most two. -/
lemma clear_pair (θ S a b τ d : ℝ) (hs : sin (θ + τ) ≠ 0) :
    trig (-2*d*sin θ) (-2*d*cos θ) (a*sin θ-b*cos θ) (a*cos θ+b*sin θ)
      ((a+4*S)*sin θ+b*cos θ) τ = 2 * (pair θ S a b τ - d) * sin (θ+τ) := by
  unfold pair radius
  rw [mul_sub, sub_mul, show 2 * (a * cos τ + b * sin τ + 2 * S * (sin θ / sin (θ + τ))) *
      sin (θ + τ) = 2 * (a * cos τ + b * sin τ) * sin (θ + τ) + 4 * S * sin θ by
        field_simp
        ring]
  rw [trig, sin_add, sin_two_mul, cos_two_mul]
  linear_combination - (2*b*cos θ) * sin_sq_add_cos_sq τ

/-- The vanishing argument for one pair of edges. -/
theorem pair_zero {θ S a b d : ℝ} (hθ : sin θ ≠ 0) {τ : Fin 5 → ℝ}
    (hinj : Function.Injective fun i => phase (τ i))
    (hs : ∀ i, sin (θ + τ i) ≠ 0) (hp : ∀ i, pair θ S a b (τ i) = d) :
    a = 0 ∧ b = 0 ∧ S = 0 ∧ d = 0 := by
  have h := five_angles hinj (a := -2*d*sin θ) (b := -2*d*cos θ)
    (c := a*sin θ-b*cos θ) (d := a*cos θ+b*sin θ) (e := (a+4*S)*sin θ+b*cos θ)
    (fun i => by rw [clear_pair θ S a b (τ i) d (hs i), hp i]; ring)
  obtain ⟨hd, _, h₁, h₂, h₃⟩ := h
  have ha : a = 0 := by
    linear_combination sin θ * h₁ + cos θ * h₂ - a * sin_sq_add_cos_sq θ
  have hb : b = 0 := by
    linear_combination - cos θ * h₁ + sin θ * h₂ - b * sin_sq_add_cos_sq θ
  subst a b
  simp [hθ] at hd h₃
  exact ⟨rfl, rfl, h₃, hd⟩

/-- The `m`-th shift from base angle `u` on an order `n` grid. -/
def shift (n : ℕ) (u : ℝ) (m : ℤ) := u - 4 * π * m / n

private lemma shift_int {n : ℕ} (hn : 5 ≤ n) (h₆ : n ≠ 6) (h₈ : n ≠ 8)
    (i j : Fin 5) (k : ℤ) (h : 2 * (j.val : ℤ) = 2 * i.val + k*n) : i = j := by
  have lo : -2 < k := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg n)
    omega
  have hi : k < 2 := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg n)
    omega
  interval_cases k <;> apply Fin.ext <;> simp only [neg_mul, one_mul, zero_mul] at h <;> omega

/-- Only orders six and eight have fewer than five distinct shifts for `n ≥ 5`. -/
theorem shift_injective {n : ℕ} (hn : 5 ≤ n) (h₆ : n ≠ 6) (h₈ : n ≠ 8) (u : ℝ) :
    Function.Injective fun i : Fin 5 => phase (shift n u i.val) := by
  intro i j h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hm := congrArg Complex.im hk
  simp [Complex.mul_im, shift] at hm
  have hn' : (n:ℝ) ≠ 0 := by positivity
  apply shift_int hn h₆ h₈ i j k
  have ht : 2 * (j.val:ℝ) = 2 * i.val + k*n := by
    field_simp at hm
    apply mul_left_cancel₀ (ne_of_gt pi_pos)
    linarith
  exact_mod_cast ht

/-- A sequence antisymmetric about both adjacent centers is identically zero. -/
theorem antisymmetric {n : ℕ} [NeZero n] {A : ZMod n → ℝ}
    (h₀ : ∀ j, A j + A (-j) = 0) (h₁ : ∀ j, A (1+j) + A (1-j) = 0) :
    ∀ j, A j = 0 := by
  have ha : ∀ i : ℕ, A i = 0 := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero =>
      have h := h₀ 0
      rw [neg_zero] at h
      rw [Nat.cast_zero]
      linarith
    | one =>
      have h := h₁ 0
      rw [add_zero, sub_zero] at h
      rw [Nat.cast_one]
      linarith
    | more i hi _ =>
      have h := h₁ (1+i)
      rw [show (1:ZMod n)+(1+i) = ↑(i+2 : ℕ) by push_cast; ring,
        show (1:ZMod n)-(1+i) = -↑i by ring] at h
      linarith [h₀ i]
  intro j
  simpa using ha j.val

end Polygon.Mirror

