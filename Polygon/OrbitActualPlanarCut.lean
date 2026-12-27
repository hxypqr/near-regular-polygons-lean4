import Polygon.OrbitActualFresnel

/-! Uniform extension of a radial time test to a Schwartz function of distance
and signed auxiliary coordinate. The cutoff is invisible on the full range D ≥ δ. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Planar
open Real Filter Topology MeasureTheory Set Hexagon.Packet Slab
open scoped ContDiff SchwartzMap
variable {δ R D s : ℝ} {a : ℝ → ℂ}

def cut (δ : ℝ) (a : ℝ → ℂ) (x : Plane) :=
  (smoothTransition (2*x 0/δ-1):ℂ) * (a (x 0+(x 1)^2) * slow (x 1) (x 0))

lemma cut_eq (hδ : 0 < δ) (hD : δ ≤ D) (a : ℝ → ℂ) (s : ℝ) :
    cut δ a !₂[D,s] = a (D+s^2) * slow s D := by
  have he : 1 ≤ 2*D/δ-1 := by rw [le_sub_iff_add_le,le_div_iff₀ hδ]; linarith
  simp [cut,smoothTransition.one_of_one_le he]

lemma cut_zero (hδ : 0 < δ) (a : ℝ → ℂ) {x : Plane} (hx : x 0 ≤ δ/2) :
    cut δ a x = 0 := by
  have he : 2*x 0/δ-1 ≤ 0 := by rw [sub_nonpos,div_le_iff₀ hδ]; linarith
  simp [cut,smoothTransition.zero_of_nonpos he]

theorem cut_smooth (hδ : 0 < δ) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (cut δ a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x 0
  · have h₁ : 0 < 2*x 0+(x 1)^2 := by positivity
    have h₂ : ContDiffAt ℝ ∞ (fun v : Plane => 2/(π*√(2*v 0+(v 1)^2))) x :=
      ContDiffAt.div contDiffAt_const (contDiffAt_const.mul
        (ContDiffAt.sqrt (by fun_prop) h₁.ne')) (mul_pos pi_pos (sqrt_pos.mpr h₁)).ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (smoothTransition.contDiffAt.comp x (f:=fun v : Plane => 2*v 0/δ-1) (by fun_prop))).mul
      ((ha.contDiffAt.comp x (f:=fun v : Plane => v 0+(v 1)^2) (by fun_prop)).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x h₂))
  have h₁ : x 0 < δ/2 := by linarith
  have h₂ : ContinuousAt (fun v : Plane => v 0) x := by fun_prop
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [h₂.eventually (eventually_lt_nhds h₁)] with v hv using cut_zero hδ a hv.le

theorem cut_compact (hδ : 0 < δ) (_hR : 0 ≤ R) (hz : ∀ t, R < t → a t = 0) :
    HasCompactSupport (cut δ a) := by
  apply (isCompact_closedBall (0:Plane) (R+1)).of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have hp : δ/2 < x 0 := by_contra fun h => hx (cut_zero hδ a (le_of_not_gt h))
  have he : x 0+(x 1)^2 ≤ R := by
    by_contra! he
    exact hx (by simp [cut,hz _ he])
  rw [Metric.mem_closedBall,dist_zero_right]
  have hn : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 1),norm_nonneg x,pow_le_pow_left₀
    (by linarith : 0 ≤ x 0) (by nlinarith [sq_nonneg (x 1)] : x 0 ≤ R) 2]

def symbol (hδ : 0 < δ) (hR : 0 ≤ R) (ha : ContDiff ℝ ∞ a)
    (hz : ∀ t, R < t → a t = 0) : 𝓢(Plane,ℂ) :=
  (cut_compact hδ hR hz).toSchwartzMap (cut_smooth hδ ha)

lemma symbol_eq (hδ : 0 < δ) (hR : 0 ≤ R) (ha : ContDiff ℝ ∞ a)
    (hz : ∀ t, R < t → a t = 0) (hD : δ ≤ D) (s : ℝ) :
    symbol hδ hR ha hz !₂[D,s] = a (D+s^2) * slow s D := cut_eq hδ hD a s

theorem even_half {f : ℝ → ℂ} (hi : Integrable f) (he : ∀ s, f (-s) = f s)
    {b : ℝ} (hz : ∀ s, b < s → f s = 0) :
    (∫ s in Ioc 0 b, f s) = (∫ s, f s) / 2 := by
  have hc := integral_comp_neg_Iic 0 f
  simp_rw [he,neg_zero] at hc
  have hb : (∫ s in Ioi (0:ℝ), f s) = ∫ s in Ioc 0 b, f s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Iic b)
      (fun s hs => hz s (lt_of_not_ge hs)), Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioi_inter_Iic]
  have eq : (∫ s, f s) = (∫ s in Iic (0:ℝ), f s) + ∫ s in Ioi (0:ℝ), f s := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.integrableOn hi.integrableOn,Iic_union_Ioi,Measure.restrict_univ]
  rw [eq,hc,hb]
  ring

lemma slice_continuous (D : ℝ) : Continuous (fun s : ℝ => (!₂[D,s] : Plane)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f:=fun s => ![D,s]) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem half_inversion (b : 𝓢(Plane,ℂ)) (D : ℝ)
    (he : ∀ s : ℝ, b !₂[D,-s] = b !₂[D,s])
    (hz : ∀ s : ℝ, R < |s| → b !₂[D,s] = 0)
    {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioc 0 R, phase (s^2/(2*t)) * b !₂[D,s]) =
      ((↑(√(2*π*t)):ℂ) * phase (π/4)) * transfer b (D,t) / 2 := by
  have hc := slice_continuous D
  have hk : HasCompactSupport (fun s : ℝ => b !₂[D,s]) := by
    apply (isCompact_closedBall (0:ℝ) R).of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro s hs
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact le_of_not_gt fun ht => hs (hz s ht)
  have hi : Integrable (fun s : ℝ => b !₂[D,s]) :=
    (b.continuous.comp hc).integrable_of_hasCompactSupport hk
  rw [← inversion b D hi ht]
  refine even_half ?_ (by intro s; rw [neg_sq,he]) (by
    intro s hs;rw [hz s (hs.trans_le (le_abs_self s)),mul_zero])
  refine hi.norm.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · exact (show Continuous (fun s : ℝ => phase (s^2/(2*t))) by unfold phase;fun_prop).mul
      (b.continuous.comp hc)
  filter_upwards with s
  simp [norm_phase]

end Polygon.Transfer.NormalForm.Cone.Planar
