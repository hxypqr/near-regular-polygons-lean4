import Polygon.OrbitWordParamFresnel

/-! # Damped normal Gaussian integrals over the signed coordinate space -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

def kernel (h t : ℝ) (x : V m) :=
  Complex.exp (-∑ i, (radius (sign i) h t)⁻¹ * (x i : ℂ)^2)

def dual (h t : ℝ) (ξ : V m) :=
  Complex.exp (∑ i, -((ξ i : ℂ)^2) * radius (sign i) h t / 4)

variable {h t : ℝ}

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
end Polygon.Transfer.NormalForm
