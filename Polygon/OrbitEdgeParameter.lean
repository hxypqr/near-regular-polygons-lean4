import Polygon.OrbitEdgeChord

/-! # Generic shear parameters for a transverse closing chord

For each fixed inner parameter b the outer double-pole specialization
runs through infinitely many distinct outer parameters a. Successive
polynomial uniqueness in a and b avoids a separate open mapping
hypothesis for the shear variables.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Real Set Module Polynomial

def M (n : ℕ) := ((n:ℝ)-2)/2
def beta (n : ℕ) := π / M n
def tau (n : ℕ) (u : ℝ) := 2*π/n * (u + M n + 3/2)
def outer (n : ℕ) (y u : ℝ) :=
  (-cot (tau n u) - y) / (2*n*(2*cot (π/n)))

variable {n : ℕ} {u : ℝ}

theorem M_gt (hn : 5 ≤ n) : 1 < M n := by
  have hm : (5:ℝ) ≤ n := by exact_mod_cast hn
  unfold M
  linarith

theorem beta_spec (hn : 5 ≤ n) :
    beta n * M n = π ∧ 0 < beta n ∧ sin (beta n) ≠ 0 := by
  have hm := M_gt hn
  have hp : 0 < M n := by linarith
  have hb : 0 < beta n := div_pos pi_pos hp
  exact ⟨div_mul_cancel₀ _ hp.ne',hb,(sin_pos_of_pos_of_lt_pi hb (div_lt_self pi_pos hm)).ne'⟩

theorem pole_free (hn : 5 ≤ n) (hu : Mirror.Generic u) (j : ℤ) :
    cos (beta n * (2*u+j)) ≠ cos (beta n) := by
  intro h
  obtain ⟨k,hk|hk⟩ := Real.cos_eq_cos_iff.mp h
  · rw [← (beta_spec hn).1] at hk
    apply hu (4*(1-k*(n-2)-j))
    apply mul_left_cancel₀ (beta_spec hn).2.1.ne'
    push_cast
    unfold M at hk
    linear_combination -4*hk
  · rw [← (beta_spec hn).1] at hk
    apply hu (4*(k*(n-2)-1-j))
    apply mul_left_cancel₀ (beta_spec hn).2.1.ne'
    push_cast
    unfold M at hk
    linear_combination 4*hk

private theorem cot_separates {x y : ℝ} (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π)
    (h : cot x = cot y) : x = y := by
  have h₁ := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have h₂ := (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,div_eq_div_iff h₁ h₂] at h
  have hz : sin (x-y) = 0 := by rw [sin_sub,h,mul_comm,sub_self]
  rcases lt_trichotomy x y with h|h|h
  · have hh := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
      (show y-x < π by linarith [hx.1,hy.2])
    rw [← neg_sub,sin_neg,hz,neg_zero] at hh
    exact (lt_irrefl _ hh).elim
  · exact h
  · exact ((sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
      (show x-y < π by linarith [hy.1,hx.2])).ne' hz).elim

theorem outer_injective (hn : 5 ≤ n) (y : ℝ) :
    InjOn (outer n y) {u | tau n u ∈ Ioo 0 π} := by
  intro u hu v hv h
  have hp : (n:ℝ) ≠ 0 := by positivity
  have hc : cot (π/n) ≠ 0 := by
    rw [cot_eq_cos_div_sin]
    exact div_ne_zero (cos_half_pos (show 3 ≤ n by omega)).ne' (Mirror.sine_ne_zero hn)
  have hd : 2*(n:ℝ)*(2*cot (π/n)) ≠ 0 := by positivity
  rw [outer,outer,div_left_inj' hd] at h
  have he := cot_separates (show tau n u ∈ Ioo 0 π from hu)
    (show tau n v ∈ Ioo 0 π from hv) (neg_injective (sub_left_inj.mp h))
  exact add_right_cancel (add_right_cancel (mul_left_cancel₀ (show 2*π/n ≠ 0 by positivity) he))

theorem valid_infinite (s : Set ℝ) (hs : ¬s.Countable) :
    {u ∈ s | Mirror.Generic u}.Infinite := by
  intro hf
  apply hs
  apply (hf.countable.union Mirror.countable_exceptional).mono
  intro u hu
  exact (em (Mirror.Generic u)).elim (fun h => Or.inl ⟨hu,h⟩) Or.inr

/-- A set of specializations on the final double pole. -/
structure Domain (n : ℕ) where
  inner : Set ℝ
  many_b : inner.Infinite
  free : ℝ → Set ℝ
  many_u : ∀ b ∈ inner, ¬(free b).Countable
  strip : ∀ b ∈ inner, ∀ u ∈ free b, tau n u ∈ Ioo 0 π
  ratio : ℝ → ℝ

def Domain.valid (D : Domain n) (b u : ℝ) := b ∈ D.inner ∧ u ∈ D.free b ∧ Mirror.Generic u

theorem Domain.unique (D : Domain n) (hn : 5 ≤ n) (Q : ℝ → ℝ → ℝ)
    (ha : ∀ b, ∃ p : ℝ[X], ∀ a, p.eval a = Q a b)
    (hb : ∃ p : ℝ[X], ∀ b, p.eval b = Q 0 b)
    (hz : ∀ b u, D.valid b u → Q (outer n (D.ratio b) u) b = 0) : Q 0 0 = 0 := by
  obtain ⟨p,hp⟩ := hb
  have he : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply D.many_b.mono
    intro b hb
    obtain ⟨q,hq⟩ := ha b
    have hq' : q = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hi := (outer_injective hn (D.ratio b)).mono
        (show {u ∈ D.free b | Mirror.Generic u} ⊆ {u | tau n u ∈ Ioo 0 π} from
          fun u hu => D.strip b hb u hu.1)
      apply ((valid_infinite _ (D.many_u b hb)).image hi).mono
      rintro _ ⟨u,hu,rfl⟩
      exact (hq _).trans ((hz b u ⟨hb,hu⟩).trans eval_zero.symm)
    change p.eval b = (0:ℝ[X]).eval b
    rw [hp,← hq,hq',eval_zero,eval_zero]
  rw [← hp,he,eval_zero]

end Closing
end OrbitMark
end Polygon
