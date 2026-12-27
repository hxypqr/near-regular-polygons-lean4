import Mathlib

/-! The angular multiplier in §6, with the rotation mode removed by the zero-mean slice. -/
noncomputable section
namespace Polygon.Mirror
open ZMod AddChar Finset
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- The multiplier is zero at `q = -1` by the field division convention. -/
def symbol (k : ZMod n) : ℂ := (stdAddChar k - 1) / (stdAddChar k + 1)

private def weighted (η : ZMod n → ℝ) (k : ZMod n) : ℂ :=
  symbol k * dft (fun j => (η j : ℂ)) k

private lemma weighted_neg (η : ZMod n → ℝ) (k : ZMod n) :
    weighted η (-k) = conj (weighted η k) := by
  have hs : symbol (-k) = conj (symbol k) := by
    simp [symbol, map_neg_eq_conj]
  rw [weighted, weighted, hs, map_mul, dft_apply, dft_apply, map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_neg, map_neg_eq_conj, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal]

/-- Real angular edge data produced by the prescribed Fourier multiplier. -/
def angular (η : ZMod n → ℝ) (j : ZMod n) : ℝ := (dft.symm (weighted η) j).re

lemma angular_coe (η : ZMod n → ℝ) (j : ZMod n) :
    (angular η j : ℂ) = dft.symm (weighted η) j := by
  apply Complex.conj_eq_iff_re.mp
  rw [invDFT_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ ?_
  intro k
  change conj (stdAddChar (k*j) • weighted η k) = stdAddChar (-k*j) • weighted η (-k)
  rw [neg_mul, map_neg_eq_conj, weighted_neg, smul_eq_mul, smul_eq_mul, map_mul]

theorem angular_dft (η : ZMod n → ℝ) (k : ZMod n) :
    dft (fun j => (angular η j : ℂ)) k =
      symbol k * dft (fun j => (η j : ℂ)) k := by
  simp only [angular_coe, LinearEquiv.apply_symm_apply, weighted]

private lemma shift_char (j k : ZMod n) :
    stdAddChar (-(j*k)) = stdAddChar k * stdAddChar (-((j+1)*k)) := by
  have h : -(j*k) = k + -((j+1)*k) := by ring
  exact (congrArg stdAddChar h).trans (stdAddChar.map_add_eq_mul _ _)

private lemma shift_term (f : ZMod n → ℂ) (k j : ZMod n) :
    stdAddChar (-(j*k)) • f (j+1) = stdAddChar k * (stdAddChar (-((j+1)*k)) • f (j+1)) := by
  simp only [smul_eq_mul, shift_char j k, mul_assoc]

private lemma dft_shift (f : ZMod n → ℂ) (k : ZMod n) :
    dft (fun j => f (j+1)) k = stdAddChar k * dft f k := by
  simp only [dft_apply, mul_sum]
  let g (j : ZMod n) := stdAddChar k * (stdAddChar (-(j*k)) • f j)
  exact (sum_congr (s₁ := univ) rfl (fun j _ => shift_term f k j)).trans
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) g)

def Alternating (η : ZMod n → ℝ) : Prop := ∀ j, η (j+1) = -η j

private lemma dft_alternating (η : ZMod n → ℝ) :
    Alternating η ↔ ∀ k, (stdAddChar k + 1) * dft (fun j => (η j : ℂ)) k = 0 := by
  let f (j : ZMod n) : ℂ := η j
  have eq (k : ZMod n) : (stdAddChar k + 1) * dft f k = 0 ↔
      dft (fun j => f (j+1)) k = dft (-f) k := by
    rw [dft_shift, map_neg, Pi.neg_apply, add_mul, one_mul, add_eq_zero_iff_eq_neg]
  constructor
  · intro h k
    apply (eq k).mpr
    have hf : (fun j => f (j+1)) = -f := by funext j; simp [f,h j]
    rw [hf]
  · intro h j
    have hf := dft.injective (funext fun k => (eq k).mp (h k))
    apply Complex.ofReal_injective
    simpa [f] using congrFun hf j

/-- Exactly the alternating mode survives after removing rotations. -/
theorem angular_zero_iff {η : ZMod n → ℝ} (hη : ∑ j, η j = 0) :
    (∀ j, angular η j = 0) ↔ Alternating η := by
  rw [dft_alternating]
  constructor
  · intro hz k
    have hm := (angular_dft η k).symm
    simp only [hz, Complex.ofReal_zero, show (fun _ : ZMod n => (0:ℂ)) = 0 by rfl,
      map_zero, Pi.zero_apply] at hm
    by_cases h : stdAddChar k + 1 = 0
    · rw [h, zero_mul]
    by_cases h' : stdAddChar k = 1
    · have hk : k = 0 := injective_stdAddChar (h'.trans stdAddChar.map_zero_eq_one.symm)
      rw [hk, dft_apply_zero, ← Complex.ofReal_sum, hη, Complex.ofReal_zero, mul_zero]
    have hs : symbol k ≠ 0 := div_ne_zero (sub_ne_zero.mpr h') h
    rw [(mul_eq_zero.mp hm).resolve_left hs, mul_zero]
  · intro h j
    have hz : dft (fun i => (angular η i : ℂ)) = 0 := by
      funext k
      rw [angular_dft, Pi.zero_apply]
      rcases mul_eq_zero.mp (h k) with hk | hk
      · rw [symbol, hk, div_zero, zero_mul]
      · rw [hk, mul_zero]
    have he := dft.injective (hz.trans (map_zero dft).symm)
    simpa using congrFun he j

omit [NeZero n] in
lemma Alternating.power {η : ZMod n → ℝ} (h : Alternating η) (j : ℕ) :
    η j = (-1)^j * η 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, h j, ih, pow_succ]
    ring

lemma Alternating.odd_zero {η : ZMod n → ℝ} (h : Alternating η) (hn : Odd n)
    (j : ZMod n) : η j = 0 := by
  have h₀ := h.power n
  rw [ZMod.natCast_self, hn.neg_one_pow] at h₀
  have he : η 0 = 0 := by linarith
  simpa [he] using h.power j.val

lemma angular_add (η ξ : ZMod n → ℝ) (j : ZMod n) :
    angular (η+ξ) j = angular η j + angular ξ j := by
  have hw : weighted (η+ξ) = weighted η + weighted ξ := by
    funext k
    have h : (fun i => ((η+ξ) i : ℂ)) =
        (fun i => (η i : ℂ)) + (fun i => (ξ i : ℂ)) := by ext; simp
    rw [weighted, h, map_add, Pi.add_apply, mul_add]
    rfl
  rw [angular, hw, map_add, Pi.add_apply, Complex.add_re]
  rfl

lemma angular_smul (r : ℝ) (η : ZMod n → ℝ) (j : ZMod n) :
    angular (r • η) j = r * angular η j := by
  have hw : weighted (r • η) = (r:ℂ) • weighted η := by
    funext k
    have h : (fun i => ((r • η) i : ℂ)) = (r:ℂ) • (fun i => (η i : ℂ)) := by
      funext i
      simp
    rw [weighted, h, _root_.map_smul, Pi.smul_apply, Pi.smul_apply, weighted, smul_eq_mul, smul_eq_mul]
    ring
  rw [angular, hw, _root_.map_smul, Pi.smul_apply, smul_eq_mul, ← Complex.real_smul, Complex.smul_re]
  rfl

end Polygon.Mirror

