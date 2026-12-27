import Polygon.OrbitWordParamFresnel
import Polygon.OrbitSpatialChainMorse

/-! # Gaussian damping in the positive transverse space

The transverse part of a subdivided leg has dimension m and signature m.
Use the same normalization as for the signed circuit integral. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain.Positive
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {m : ℕ}

abbrev I (m : ℕ) := Fin m
abbrev V (m : ℕ) := Heights m
def sign (_ : I m) : ℝ := 1

lemma sign_cases (i : I m) : sign i = 1 ∨ sign i = -1 := .inl rfl
lemma sign_sum : (∑ i : I m, sign i) = (m:ℝ) := by simp [I,sign]
lemma index_card (m : ℕ) : Fintype.card (I m) = m := Fintype.card_fin _

def Q (x : V m) := ∑ i, sign i * x i ^ 2 / 2

def pairing (ξ x : V m) := ∑ i, ξ i * x i

def factor (m : ℕ) (h t : ℝ) := ∏ i : I m, root (sign i) h t

variable {h : ℝ}
lemma radius_ne (i : I m) (hh : 0 < h) : radius (sign i) h 0 ≠ 0 :=
  NormalForm.radius_ne (m:=0) (.inl 0) hh

lemma root_continuous (i : I m) (hh : 0 < h) :
    ContinuousAt (root (sign i) h) 0 :=
  NormalForm.root_continuous (m:=0) (.inl 0) hh

lemma root_zero (i : I m) (hh : 0 < h) :
    root (sign i) h 0 = (↑(√(2*π*h)):ℂ) * phase (sign i * π/4) :=
  NormalForm.root_zero (m:=0) (.inl 0) hh

lemma factor_continuous (hh : 0 < h) : ContinuousAt (factor m h) 0 :=
  tendsto_finsetProd _ (fun i _ => (root_continuous i hh).tendsto)

lemma factor_zero (hh : 0 < h) :
    factor m h 0 = (↑(√(2*π*h)^m):ℂ) * phase ((m:ℝ)*π/4) := by
  simp only [factor,root_zero _ hh,prod_mul_distrib,prod_const,card_univ,index_card,
    Complex.ofReal_pow,phase,← Complex.exp_sum]
  rw [← sum_mul,← Complex.ofReal_sum,← sum_div,← sum_mul,sign_sum]

def kernel (h t : ℝ) (x : V m) :=
  Complex.exp (-∑ i, (radius (sign i) h t)⁻¹ * (x i : ℂ)^2)

def dual (h t : ℝ) (ξ : V m) :=
  Complex.exp (∑ i, -((ξ i : ℂ)^2) * radius (sign i) h t / 4)

variable {t : ℝ}

lemma kernel_norm (h : ℝ) (ht : 0 < t) (x : V m) : ‖kernel h t x‖ ≤ 1 := by
  rw [kernel,Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re,neg_nonpos,Complex.re_sum]
  apply sum_nonneg
  intro i _
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
  exact mul_nonneg (radius_pos _ _ ht).le (sq_nonneg _)

lemma dual_norm (h : ℝ) (ht : 0 < t) (ξ : V m) : ‖dual h t ξ‖ ≤ 1 := by
  rw [dual,Complex.norm_exp,Real.exp_le_one_iff,Complex.re_sum]
  apply sum_nonpos
  intro i _
  rw [← Complex.ofReal_pow,← Complex.ofReal_neg,show (4:ℂ) = ↑(4:ℝ) by norm_num,
    Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  have : (radius (sign i) h t).re = t := by simp [radius]
  rw [this]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) ht.le) (by norm_num)

lemma kernel_continuous (h t : ℝ) : Continuous (kernel (m:=m) h t) := by unfold kernel;fun_prop

lemma dual_continuous (h t : ℝ) : Continuous (dual (m:=m) h t) := by unfold dual;fun_prop

lemma kernel_zero (hh : 0 < h) (x : V m) : kernel h 0 x = phase (Q x / h) := by
  unfold kernel phase Q
  congr 1
  rw [sum_div,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hi := Complex.I_ne_zero
  rcases sign_cases i with h'|h' <;> rw [h',radius] <;> push_cast <;>
    simp only [zero_add] <;> field_simp <;> ring_nf <;> simp [Complex.I_sq]

lemma dual_zero (h : ℝ) (ξ : V m) : dual h 0 ξ = phase (-h * Q ξ) := by
  unfold dual phase Q
  congr 1
  rw [Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  unfold radius
  push_cast
  ring

lemma kernel_integrable (h : ℝ) (ht : 0 < t) : Integrable (kernel (m:=m) h t) := by
  unfold kernel
  simpa only [zero_mul,sum_const_zero,add_zero] using
    GaussianFourier.integrable_cexp_neg_sum_mul_add (fun i : I m => radius_pos (sign i) h ht) (fun _ => 0)

lemma fourier (h : ℝ) (ht : 0 < t) (ξ : V m) :
    (∫ x, kernel h t x * phase (pairing ξ x)) = factor m h t * dual h t ξ := by
  have hg := GaussianFourier.integral_cexp_neg_sum_mul_add
    (fun i : I m => radius_pos (sign i) h ht) (fun i => (ξ i:ℂ)*Complex.I)
  convert hg using 1
  · apply integral_congr_ae
    filter_upwards with x
    rw [kernel,phase,← Complex.exp_add,pairing,Complex.ofReal_sum,Finset.sum_mul]
    congr 2
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  · rw [prod_mul_distrib,dual,Complex.exp_sum]
    congr 1
    · simp only [factor,root,div_inv_eq_mul]
    · apply prod_congr rfl
      intro i _
      rw [mul_pow,Complex.I_sq]
      congr 1
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring


end Polygon.Transfer.NormalForm.Sectors.Chain.Positive

