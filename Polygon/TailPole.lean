import Polygon.TailContour

/-! Bounds on rays at angle π/4. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

def OnRay (v : ℂ) : Prop := v.re = 1 ∧ |v.im| = 1

lemma lo_on : OnRay lo := ⟨lo_re,by simp [lo]⟩
lemma hi_on : OnRay hi := ⟨hi_re,by simp [hi]⟩

def shift (v : ℂ) (a s : ℝ) := (a:ℂ) - (s:ℂ) * v
def phase (v : ℂ) (a t s : ℝ) := Complex.exp (t * shift v a s)
def pole (v : ℂ) (a : ℝ) (k : ℕ) (t s : ℝ) := v * phase v a t s / shift v a s ^ k
def moment (v : ℂ) (a : ℝ) (k : ℕ) (t : ℝ) := ∫ s in Ioi (0:ℝ), pole v a k t s
def jump (a : ℝ) (k : ℕ) (t : ℝ) := moment lo a k t - moment hi a k t

variable {v : ℂ} {a t : ℝ}

lemma shift_re (hv : OnRay v) (a s : ℝ) : (shift v a s).re = a - s := by
  rw [shift,Complex.sub_re,Complex.ofReal_re,Complex.re_ofReal_mul,hv.1,mul_one]

lemma abs_le_shift (hv : OnRay v) (a s : ℝ) : |s| ≤ ‖shift v a s‖ := by
  have h := Complex.abs_im_le_norm (shift v a s)
  rwa [shift,Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,Complex.im_ofReal_mul,
    abs_mul,hv.2,mul_one] at h

lemma shift_lower (hv : OnRay v) (a s : ℝ) : |a| / 2 ≤ ‖shift v a s‖ := by
  have hr := Complex.abs_re_le_norm (shift v a s)
  rw [shift_re hv] at hr
  have hh : |a| ≤ |a - s| + |s| := by simpa only [sub_add_cancel] using abs_add_le (a-s) s
  linarith [abs_le_shift hv a s]

lemma shift_ne (hv : OnRay v) (ha : a ≠ 0) (s : ℝ) : shift v a s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr ha)) (shift_lower hv _ _))

lemma phase_norm (hv : OnRay v) (a t s : ℝ) : ‖phase v a t s‖ = exp (t*(a-s)) := by
  rw [phase,Complex.norm_exp,Complex.re_ofReal_mul,shift_re hv]

lemma cont_pole (hv : OnRay v) (ha : a ≠ 0) (k : ℕ) (t : ℝ) :
    Continuous (pole v a k t) := by
  unfold pole
  refine Continuous.div (by unfold phase shift; fun_prop) (by unfold shift; fun_prop)
    fun s => pow_ne_zero _ (shift_ne hv ha s)

lemma pole_bound (hv : OnRay v) (ha : a ≠ 0) (k : ℕ) (t s : ℝ) :
    ‖pole v a k t s‖ ≤ exp (-t*s) * (‖v‖ * exp (t*a) / (|a|/2)^k) := by
  rw [pole,norm_div,norm_pow,norm_mul,phase_norm hv]
  refine le_trans (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (half_pos (abs_pos.mpr ha)) k)
    (pow_le_pow_left₀ (by positivity) (shift_lower hv a s) k)) ?_
  rw [show t*(a-s) = -t*s+t*a by ring,exp_add]
  exact le_of_eq (by ring)

lemma pole_int (hv : OnRay v) (ha : a ≠ 0) (k : ℕ) (ht : 0 < t) :
    IntegrableOn (pole v a k t) (Ioi 0) := by
  exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).integrable.mul_const
    (‖v‖ * exp (t*a) / (|a|/2)^k)).mono' (cont_pole hv ha k t).aestronglyMeasurable
      (ae_of_all _ (pole_bound hv ha k t))

end Polygon.Tail
