import Polygon.OrbitHexWaveTrace
import Polygon.OrbitWordPrincipal

/-! # The normal Fresnel factor for a circuit of any positive length -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

abbrev I (m : ℕ) := Fin (m+1) ⊕ Fin m ⊕ Fin m
abbrev V (m : ℕ) := I m → ℝ

def sign : I m → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => -1

lemma sign_cases (i : I m) : sign i = 1 ∨ sign i = -1 := by
  rcases i with _|(_|_) <;> simp [sign]

lemma sign_sum : (∑ i : I m, sign i) = (m:ℝ)+1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [sign]

lemma index_card (m : ℕ) : Fintype.card (I m) = m+1+m+m := by
  simp [I,add_assoc]

def Q (x : V m) := ∑ i, sign i * x i ^ 2 / 2

def pairing (ξ x : V m) := ∑ i, ξ i * x i

def radius (d h t : ℝ) : ℂ := t + (↑(2*h*d):ℂ)*Complex.I

def root (d h t : ℝ) := ((π:ℂ) * radius d h t) ^ ((1:ℂ)/2)

def factor (m : ℕ) (h t : ℝ) := ∏ i : I m, root (sign i) h t

variable {h t : ℝ}

lemma radius_pos (d h : ℝ) (ht : 0 < t) : 0 < (radius d h t)⁻¹.re := by
  have hr : (radius d h t).re = t := by simp [radius]
  have hn : radius d h t ≠ 0 := by intro h;rw [h,Complex.zero_re] at hr;linarith
  rw [Complex.inv_re,hr]
  exact div_pos ht (Complex.normSq_pos.mpr hn)

lemma radius_ne (i : I m) (hh : 0 < h) : radius (sign i) h 0 ≠ 0 := by
  rcases sign_cases i with hi|hi <;> simp [radius,hi,hh.ne']

lemma root_continuous (i : I m) (hh : 0 < h) :
    ContinuousAt (root (sign i) h) 0 := by
  have hv : (π:ℂ) * radius (sign i) h 0 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    rcases sign_cases i with hi|hi <;> simp [radius,hi,hh.ne',Real.pi_ne_zero]
  exact (continuousAt_cpow_const hv).comp (f:=fun t => (π:ℂ) * radius (sign i) h t)
    (show ContinuousAt (fun t => (π:ℂ) * radius (sign i) h t) 0 by unfold radius;fun_prop)

lemma root_zero (i : I m) (hh : 0 < h) :
    root (sign i) h 0 = (↑(√(2*π*h)):ℂ) * phase (sign i * π/4) := by
  have hp : 0 < 2*π*h := by positivity
  have he : (↑(√(2*π*h)):ℂ) = Complex.exp ((Real.log (2*π*h):ℂ)/2) := by
    rw [sqrt_eq_rpow,Real.rpow_def_of_pos hp,Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [root,he,phase,← Complex.exp_add]
  have hs : (π:ℂ) * radius (sign i) h 0 =
      (↑(2*π*h):ℂ) * ((sign i:ℂ) * Complex.I) := by
    simp only [radius,Complex.ofReal_zero,zero_add]
    push_cast
    ring
  have hn : (sign i:ℂ) * Complex.I ≠ 0 := by rcases sign_cases i with hi|hi <;> simp [hi]
  rw [hs,Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') hn),
    Complex.log_ofReal_mul hp hn]
  congr 1
  rcases sign_cases i with hi|hi <;> simp [hi,Complex.log_I,Complex.log_neg_I] <;> ring

lemma factor_continuous (hh : 0 < h) : ContinuousAt (factor m h) 0 :=
  tendsto_finsetProd _ (fun i _ => (root_continuous i hh).tendsto)

lemma factor_zero (hh : 0 < h) :
    factor m h 0 = (↑(√(2*π*h)^(m+1+m+m)):ℂ) * phase (((m:ℝ)+1)*π/4) := by
  simp only [factor,root_zero _ hh,prod_mul_distrib,prod_const,card_univ,index_card,
    Complex.ofReal_pow,phase,← Complex.exp_sum]
  rw [← sum_mul,← Complex.ofReal_sum,← sum_div,← sum_mul,sign_sum]


end Polygon.Transfer.NormalForm
