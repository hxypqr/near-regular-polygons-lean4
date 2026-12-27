import Polygon.OrbitHexWaveCauchy

/-! Fourier coefficients on the unit interval. Integration by parts
is iterated on two smooth amplitudes so that a single factor 1/h is
lost per step, independently of the spectral data. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology MeasureTheory
open scoped ContDiff

def e (k : ℤ) (t : ℝ) := phase (2*π*k*t)

lemma e_norm (k : ℤ) (t : ℝ) : ‖e k t‖ = 1 := norm_phase _

lemma fourier_e (k : ℤ) (t : ℝ) : fourier k (t : AddCircle (1:ℝ)) = e k t := by
  rw [fourier_coe_apply,e,phase]
  push_cast
  congr 1
  ring

def fc (f : ℝ → ℂ) (k : ℤ) := fourierCoeffOn (show (0:ℝ) < 1 by norm_num) f k

lemma fc_integral (f : ℝ → ℂ) (k : ℤ) : fc f k = ∫ t in (0:ℝ)..1, e (-k) t * f t := by
  rw [fc,fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul,smul_eq_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fourier_coe_apply,e,phase]
  push_cast
  congr 2
  ring

lemma fc_add (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fc (f+g) k = fc f k + fc g k := by
  have he : Continuous (e (-k)) := by unfold e phase; fun_prop
  simp only [fc_integral,Pi.add_apply,mul_add]
  exact intervalIntegral.integral_add ((he.mul hf).intervalIntegrable _ _)
    ((he.mul hg).intervalIntegrable _ _)

lemma fc_bound {f : ℝ → ℂ} (k : ℤ) {B : ℝ} (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖f t‖ ≤ B) :
    ‖fc f k‖ ≤ B := by
  rw [fc_integral]
  have hi : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖e (-k) t * f t‖ ≤ B := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t ht
    rw [norm_mul,e_norm,one_mul]
    exact hb t ⟨ht.1.le,ht.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hi

lemma fc_step {f g : ℝ → ℂ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hf : f 1 = f 0) {k : ℤ} (hk : k ≠ 0) :
    ‖fc f k‖ ≤ ‖fc g k‖ / width k := by
  have hi := fourierCoeffOn_of_hasDerivAt zero_lt_one hk (fun t _ => h t)
    (hg.intervalIntegrable _ _)
  rw [fc,hi,hf,sub_self,mul_zero,zero_sub,Complex.ofReal_one,Complex.ofReal_zero,
    sub_zero,one_mul,norm_mul,norm_neg,norm_div,norm_one,norm_mul,norm_mul,norm_mul,
    norm_neg,Complex.norm_ofNat,Complex.norm_real,Complex.norm_I,mul_one,Complex.norm_intCast]
  rw [width,if_neg hk,fc,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr (by exact_mod_cast hk))
  rw [Real.norm_of_nonneg pi_pos.le]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])

structure Amplitude (a : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  low : a =ᶠ[𝓝 0] 0
  high : a =ᶠ[𝓝 1] 0

def signal (a : ℝ → ℂ) (p : ℝ → ℝ) (h t : ℝ) : ℂ := a t * phase (p t / h)

variable {a : ℝ → ℂ} {p : ℝ → ℝ}

lemma smooth_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  exact ContDiff.deriv' (by simpa using hf)

lemma Amplitude.derivative (ha : Amplitude a) : Amplitude (deriv a) where
  smooth := smooth_deriv ha.smooth
  low := by simpa using ha.low.deriv
  high := by simpa using ha.high.deriv

def shifted (a : ℝ → ℂ) (p : ℝ → ℝ) (t : ℝ) :=
  a t * ↑(deriv p t) * Complex.I

lemma Amplitude.shift (ha : Amplitude a) (hp : ContDiff ℝ ∞ p) :
    Amplitude (shifted a p) where
  smooth := by
    have hw := smooth_deriv hp
    have hu := ha.smooth
    exact (hu.mul (Complex.ofRealCLM.contDiff.comp hw)).mul contDiff_const
  low := by filter_upwards [ha.low] with t ht; simp [shifted,ht]
  high := by filter_upwards [ha.high] with t ht; simp [shifted,ht]

lemma Amplitude.continuous (ha : Amplitude a) (hp : ContDiff ℝ ∞ p) (h : ℝ) :
    Continuous (signal a p h) := by
  have hw := ha.smooth.continuous
  have hu := hp.continuous
  unfold signal phase
  fun_prop

lemma Amplitude.signal_deriv (ha : Amplitude a) (hp : ContDiff ℝ ∞ p) (h t : ℝ) :
    HasDerivAt (signal a p h)
      (signal (deriv a) p h t + (h:ℂ)⁻¹ * signal (shifted a p) p h t) t := by
  have h₁ := (ha.smooth.differentiable (by simp) t).hasDerivAt
  have h₂ := (((hp.differentiable (by simp) t).hasDerivAt.div_const h).ofReal_comp.mul_const
    Complex.I).cexp
  convert h₁.mul h₂ using 1 <;> first | rfl | (simp [signal,phase,shifted,div_eq_mul_inv]; ring)

end Polygon.Hexagon.Packet
