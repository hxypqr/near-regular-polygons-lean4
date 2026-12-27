import Polygon.OrbitActualPlanarCut
import Polygon.OrbitAxisFront

/-! Exact extension across h=0 of the amplitude of each short direct image. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Hexagon.Packet Planar
open scoped ContDiff SchwartzMap
variable (W : Slab) {δ R D h p : ℝ}

lemma testA_zero (t : ℝ) (ht : W.hi < t) : -deriv W.strip t = 0 := by
  have hv := W.strip_outside (t:=t) fun h => (not_lt.mpr h.2) ht
  simp [hv.deriv_eq]

lemma testB_zero (t : ℝ) (ht : W.hi < t) : -Complex.I * W.strip t = 0 := by
  have hv := W.strip_outside (t:=t) fun h => (not_lt.mpr h.2) ht
  rw [hv.eq_of_nhds,mul_zero]

def liftA (hδ : 0 < δ) : 𝓢(Plane,ℂ) :=
  Planar.symbol (a:=fun t => -deriv W.strip t) hδ (W.pos.le.trans W.ordered)
    ((contDiff_infty_iff_deriv.mp W.strip_smooth).2.neg) W.testA_zero

def liftB (hδ : 0 < δ) : 𝓢(Plane,ℂ) :=
  Planar.symbol (a:=fun t => -Complex.I * W.strip t) hδ (W.pos.le.trans W.ordered)
    (contDiff_const.mul W.strip_smooth) W.testB_zero

lemma liftA_eq (hδ : 0 < δ) (hD : δ ≤ D) (s : ℝ) :
    W.liftA hδ !₂[D,s] = W.slowA s D :=
  Planar.symbol_eq hδ (W.pos.le.trans W.ordered) _ W.testA_zero hD s

lemma liftB_eq (hδ : 0 < δ) (hD : δ ≤ D) (s : ℝ) :
    W.liftB hδ !₂[D,s] = W.slowB s D :=
  Planar.symbol_eq hδ (W.pos.le.trans W.ordered) _ W.testB_zero hD s

lemma half_range {s : ℝ} (hd : 0 < D) (hs : √W.hi < |s|) : W.hi < D+s^2 := by
  have h := pow_lt_pow_left₀ hs (sqrt_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs,sq_sqrt (W.pos.le.trans W.ordered)] at h
  linarith

lemma quadratic (hδ : 0 < δ) (hD : δ ≤ D) {t : ℝ} (ht : 0 < t) :
    W.planeAmplitude D (1/(2*t)) = ((↑(√(2*π*t)):ℂ) * phase (π/4)) / 2 *
      (transfer (W.liftA hδ) (D,t) + (↑(1/(2*t)):ℂ) * transfer (W.liftB hδ) (D,t)) := by
  have hd := hδ.trans_le hD
  have heA (s : ℝ) : W.liftA hδ !₂[D,-s] = W.liftA hδ !₂[D,s] := by
    simp [W.liftA_eq hδ hD,slowA,slow]
  have heB (s : ℝ) : W.liftB hδ !₂[D,-s] = W.liftB hδ !₂[D,s] := by
    simp [W.liftB_eq hδ hD,slowB,slow]
  have hzA (s : ℝ) (hs : √W.hi < |s|) : W.liftA hδ !₂[D,s] = 0 := by
    rw [W.liftA_eq hδ hD,slowA,W.testA_zero _ (W.half_range hd hs),zero_mul]
  have hzB (s : ℝ) (hs : √W.hi < |s|) : W.liftB hδ !₂[D,s] = 0 := by
    rw [W.liftB_eq hδ hD,slowB,W.testB_zero _ (W.half_range hd hs),zero_mul]
  have hi (a : 𝓢(Plane,ℂ)) : IntegrableOn
      (fun s : ℝ => phase (s^2/(2*t)) * a !₂[D,s]) (Ioc 0 (√W.hi)) :=
    ((show Continuous (fun s : ℝ => phase (s^2/(2*t))) by unfold phase;fun_prop).mul
      (a.continuous.comp (slice_continuous D))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [W.plane_integral (z:=(D,1/(2*t))) hd]
  calc
    _ = ∫ s in Ioc 0 (√W.hi), (phase (s^2/(2*t)) * W.liftA hδ !₂[D,s] +
        (↑(1/(2*t)):ℂ) * (phase (s^2/(2*t)) * W.liftB hδ !₂[D,s])) := by
      apply integral_congr_ae
      filter_upwards with s
      rw [planeProfile_eq,Panel.radial,W.liftA_eq hδ hD,W.liftB_eq hδ hD,
        show 1/(2*t)*s^2 = s^2/(2*t) by ring]
      ring
    _ = _ := by
      rw [integral_add (hi (W.liftA hδ)) ((hi (W.liftB hδ)).const_mul _),integral_const_mul,
        half_inversion _ D heA hzA ht,half_inversion _ D heB hzB ht]
      ring

/-- A smooth amplitude, defined at zero and also for negative h. -/
def extension (hδ : 0 < δ) (z : ℝ × ℝ × ℝ) :=
  ((↑(√(π/z.2.2)):ℂ) * phase (π/4) / 2) *
    ((z.1:ℂ) * transfer (W.liftA hδ) (z.2.1,z.1/(2*z.2.2)) +
     (z.2.2:ℂ) * transfer (W.liftB hδ) (z.2.1,z.1/(2*z.2.2)))

theorem extension_smooth (hδ : 0 < δ) (z : ℝ × ℝ × ℝ) (hp : 0 < z.2.2) :
    ContDiffAt ℝ ∞ (W.extension hδ) z := by
  have h₁ := transfer_smooth (W.liftA hδ)
  have h₂ := transfer_smooth (W.liftB hδ)
  have h₃ : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => √(π/v.2.2)) z :=
    ContDiffAt.sqrt (ContDiffAt.div contDiffAt_const (by fun_prop) hp.ne')
      (div_pos pi_pos hp).ne'
  have h₄ : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => v.1/(2*v.2.2)) z :=
    ContDiffAt.div (by fun_prop) (by fun_prop) (mul_pos (by norm_num) hp).ne'
  change ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ =>
    (Complex.ofRealCLM (√(π/z.2.2)) * phase (π/4) / 2) *
      (Complex.ofRealCLM z.1 * transfer (W.liftA hδ) (z.2.1,z.1/(2*z.2.2)) +
       Complex.ofRealCLM z.2.2 * transfer (W.liftB hδ) (z.2.1,z.1/(2*z.2.2)))) z
  fun_prop

theorem extension_eq (hδ : 0 < δ) (hh : 0 < h) (hD : δ ≤ D) (hp : 0 < p) :
    W.extension hδ (h,D,p) = W.semiAmplitude h D p := by
  have ht : 0 < h/(2*p) := by positivity
  have hq := W.quadratic hδ hD ht
  rw [show 1/(2*(h/(2*p))) = p/h by field_simp] at hq
  have hr : √h * √(2*π*(h/(2*p))) = h * √(π/p) := by
    rw [←sqrt_mul hh.le,show h*(2*π*(h/(2*p))) = h^2*(π/p) by ring,
      sqrt_mul (sq_nonneg h),sqrt_sq hh.le]
  have hs := congrArg Complex.ofReal hr
  push_cast at hs
  rw [extension,semiAmplitude,hq]
  dsimp only
  rw [←mul_assoc,←mul_div_assoc,←mul_assoc,hs]
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  push_cast
  field_simp

theorem extension_zero_raw (hδ : 0 < δ) (hD : δ ≤ D) (p : ℝ) :
    W.extension hδ (0,D,p) =
      (↑(√(π/p)):ℂ) * phase (π/4) / 2 * ((p:ℂ) * W.slowB 0 D) := by
  simp [extension,transfer_zero,W.liftB_eq hδ hD]

lemma phase_quarter : phase (π/4) * (-Complex.I) = phase (-π/4) := by
  have hi : phase (-(π/2)) = -Complex.I := by
    rw [phase]
    norm_num [Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  rw [←hi,←phase_add,show π/4 + -(π/2) = -π/4 by ring]

lemma root_outgoing (hd : 0 < D) (hp : 0 < p) :
    √(π/p) * p / (π*√(2*D)) = (√p / √(2*π)) / √D := by
  rw [sqrt_div pi_pos.le,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hπ : 0 < √π := by positivity
  have hn : 0 < √p := by positivity
  field_simp
  ring_nf
  simp only [sq_sqrt pi_pos.le,sq_sqrt hp.le]
  ring

theorem extension_zero (hδ : 0 < δ) (hD : δ ≤ D) (hp : 0 < p) :
    W.extension hδ (0,D,p) =
      Sectors.CornerPlan.outgoingFactor p * (W.strip D / (√D:ℂ)) := by
  rw [W.extension_zero_raw hδ hD,slowB,slow,Sectors.CornerPlan.outgoingFactor,←phase_quarter]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  have he := congrArg Complex.ofReal (root_outgoing (hδ.trans_le hD) hp)
  push_cast at he ⊢
  rw [show (↑(√(π/p)):ℂ) * phase (π/4) / 2 * ((p:ℂ) *
    (-Complex.I * W.strip D * (2/((π:ℂ) * ↑(√(2*D)))))) =
    phase (π/4) * -Complex.I * W.strip D *
      (↑(√(π/p)) * ↑p / ((π:ℂ) * ↑(√(2*D)))) by ring,he]
  ring

end Polygon.Transfer.NormalForm.Cone.Slab
