import Polygon.OrbitHexWaveSommerfeldTime

/-! The Gaussian density and its action on the primitive of an even wave. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E} {a B : ℝ}

def anti (f : ℝ → E) (t : ℝ) := ∫ s in (0:ℝ)..t, f s

def density (a t : ℝ) := exp (-(t^2/(4*a))) / (2*√(π*a))

lemma density_deriv (ha : 0 < a) (t : ℝ) :
    HasDerivAt (density a) (-testing a t) t := by
  unfold density
  have hh := (((((hasDerivAt_id' t).pow 2).div_const (4*a)).neg).exp).div_const (2*√(π*a))
  convert hh using 1 <;> first | rfl | (unfold testing;norm_num;field_simp)

lemma anti_deriv (hc : Continuous f) (t : ℝ) : HasDerivAt (anti f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

omit [CompleteSpace E] in
lemma anti_bound (hb : ∀ t, ‖f t‖ ≤ B) {t : ℝ} (ht : 0 < t) : ‖anti f t‖ ≤ t * B := by
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (fun s _ => hb s)
  simpa only [anti,sub_zero,abs_of_pos ht,mul_comm] using hu

lemma moment_int (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun t => t^n * exp (-(t^2/(4*a)))) (Ioi (0:ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1/(4*a))
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : -1 < (n:ℝ))
  simpa only [rpow_natCast,neg_mul,one_mul,div_eq_mul_inv,mul_comm (4*a)⁻¹] using h

omit [CompleteSpace E] in
lemma density_int (ha : 0 < a) (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) :
    IntegrableOn (fun t => density a t • f t) (Ioi (0:ℝ)) := by
  have hd : Continuous (density a) := by unfold density;fun_prop
  refine (((moment_int ha 0).div_const (2*√(π*a))).mul_const B).mono'
    (hd.smul hc).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul,pow_zero,one_mul,density,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb t) (by positivity)

lemma anti_int (ha : 0 < a) (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) :
    IntegrableOn (fun t => density a t • anti f t) (Ioi (0:ℝ)) ∧
      IntegrableOn (fun t => testing a t • anti f t) (Ioi (0:ℝ)) := by
  have hf : Continuous (anti f) := continuous_iff_continuousAt.mpr
    fun t => (anti_deriv hc t).continuousAt
  have hd : Continuous (density a) := by unfold density;fun_prop
  have ht : Continuous (testing a) := by unfold testing;fun_prop
  constructor
  · refine (((moment_int ha 1).div_const (2*√(π*a))).mul_const B).mono'
      (hd.smul hf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht' : 0 < t)
    rw [norm_smul,pow_one,density,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (anti_bound hb ht') (by positivity)).trans_eq (by ring)
  refine (((moment_int ha 2).div_const (4*a*√(π*a))).mul_const B).mono'
    (ht.smul hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht' : 0 < t)
  rw [norm_smul,testing,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (anti_bound hb ht') (by positivity)).trans_eq (by ring)

theorem anti_average (ha : 0 < a) (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) :
    (∫ t in Ioi (0:ℝ), testing a t • anti f t) =
      ∫ t in Ioi (0:ℝ), density a t • f t := by
  let g := density a • anti f
  let h := fun t => density a t • f t - testing a t • anti f t
  have hd (t : ℝ) : HasDerivAt g (h t) t := by
    simpa [g,h,sub_eq_add_neg,add_comm] using
      (density_deriv ha t).smul (anti_deriv hc t)
  obtain ⟨hg,hi⟩ := anti_int ha hc hb
  have hj := density_int ha hc hb
  have hh : IntegrableOn h (Ioi (0:ℝ)) := hj.sub hi
  have hu := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hd t) hh hg
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hh hu
  have hz : g 0 = 0 := by simp [g,anti]
  unfold h at he
  rw [integral_sub hj hi,hz,sub_zero] at he
  exact (sub_eq_zero.mp he).symm

end Polygon.CornerRate.Angle.Sommerfeld
