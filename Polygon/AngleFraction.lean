import Mathlib

/-! Real partial fractions for the angle function. The summands are
rational, so strict convexity can be checked by a three-point identity. -/

noncomputable section
namespace Polygon.Angles
open Real Set Filter
open scoped Topology

def target (n : ℕ) : ℝ := (n:ℝ)/((n:ℝ)-2)

def G (x : ℝ) : ℝ :=
  if x = 1 then π/2 else Real.cot (π/(2*x))/(1-1/x)

def pole (n : ℕ) : ℝ := 4*((n:ℝ)+1)^2

lemma pole_le (n : ℕ) : 4 ≤ pole n := by
  unfold pole
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

lemma denom_pos {x d : ℝ} (hd : 4 ≤ d) (hx : 1 ≤ x) : 0 < d*x^2-1 := by
  have hh : 1 ≤ x^2 := by nlinarith
  nlinarith

def frac (n : ℕ) (x : ℝ) : ℝ := 4*x/(pole n*x^2-1)

private lemma avoid_int {x : ℝ} (hx : 1 ≤ x) :
    ((1/(2*x):ℝ):ℂ) ∈ Complex.integerComplement := by
  have hp : 0 < x := by linarith
  have hu : 0 < 1/(2*x) := by positivity
  have hl : 1/(2*x) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rintro ⟨z,hz⟩
  have he := congrArg Complex.re hz
  simp only [Complex.intCast_re,Complex.ofReal_re] at he
  rw [← he] at hu hl
  have hu' : (0:ℤ)<z := by exact_mod_cast hu
  have hl' : z < (1:ℤ) := by exact_mod_cast hl
  omega

private lemma frac_eq {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    cotTerm (((1/(2*x):ℝ)):ℂ) n = ((-(frac n x):ℝ):ℂ) := by
  have hp : 0 < x := by linarith
  rw [cotTerm_identity (avoid_int hx)]
  have he : 2 * (1/(2*x)) *
      (1/((1/(2*x)+((n:ℝ)+1))*(1/(2*x)-((n:ℝ)+1)))) = -frac n x := by
    have h₁ : 0 < 1/(2*x)+((n:ℝ)+1) := by positivity
    have h₂ : 1/(2*x)-((n:ℝ)+1) < 0 := sub_neg.mpr (by
      have h : 1/(2*x) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith [Nat.cast_nonneg (α:=ℝ) n])
    have h₃ := denom_pos (pole_le n) hx
    unfold frac
    rw [← neg_div, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero h₁.ne' h₂.ne) h₃.ne']
    field_simp
    unfold pole
    ring
  exact_mod_cast he

lemma frac_sum {x : ℝ} (hx : 1 ≤ x) :
    HasSum (fun n : ℕ => frac n x) (2*x - π * Real.cot (π/(2*x))) := by
  have hp : 0 < x := by linarith
  have hh := (summable_cotTerm (avoid_int hx)).hasSum
  rw [← cot_series_rep' (avoid_int hx)] at hh
  simp_rw [frac_eq hx] at hh
  have hsub : HasSum (fun n : ℕ => -frac n x) (π * Real.cot (π/(2*x))-2*x) := by
    apply Complex.hasSum_ofReal.mp
    convert hh using 1
    push_cast
    field_simp
  simpa only [neg_sub,neg_neg] using hsub.neg

def kernel (d x : ℝ) : ℝ := (x+1)/(d*x^2-1)

def term (n : ℕ) (x : ℝ) : ℝ := frac n 1 * (x+1+kernel (pole n) x)

lemma frac_one : HasSum (fun n : ℕ => frac n 1) 2 := by
  simpa [Real.cot_eq_cos_div_sin] using frac_sum (x:=1) le_rfl

lemma term_sum_gt {x : ℝ} (hx : 1 < x) :
    HasSum (fun n => term n x) (π * G x) := by
  have h := ((frac_one.mul_left x).sub (frac_sum hx.le)).mul_left (1-1/x)⁻¹
  have hp : 0 < x := by linarith
  have hne : 0 < 1-1/x := sub_pos.mpr ((div_lt_one hp).mpr hx)
  have he : (1-1/x)⁻¹ * (x*2 - (2*x - π * Real.cot (π/(2*x)))) = π * G x := by
    rw [G,if_neg hx.ne']
    ring
  rw [he] at h
  apply h.congr_fun
  intro n
  have h₁ := denom_pos (pole_le n) hx.le
  have h₂ : 0 < pole n - 1 := by linarith [pole_le n]
  have h₃ : 0 < x-1 := by linarith
  unfold term kernel frac
  simp only [one_pow,mul_one]
  field_simp
  ring

end Polygon.Angles
