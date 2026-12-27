import Polygon.OrbitWordParamConeLineAverage

/-! # Interior integration in the two-dimensional moving screen -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {z : Foci} {v : Plane} {d : ℝ}

def localWeight (v : Plane) (f : Plane → ℂ) (w : Foci) (t : ℝ) :=
  (cut t : ℂ) * f (translated w.1 v t)

def integrand (W V : Slab) (f : Plane → ℂ) (T h : ℝ) (w : Foci) (y : Plane) :=
  f y * W.planar (dist y w.2.1) h (p₁ w) T * V.planar (dist y w.2.2.1) h (p₂ w) T

lemma chart_shift (hd : 0 < d) (hv : ‖v‖ ≤ 1)
    (y : Plane) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist y (translated y (d • v) t) ≤ d/2 := by
  rw [translated,dist_self_add_right,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg hd.le]
  have h : |t-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (mul_le_mul h (mul_le_of_le_one_right hd.le hv) (by positivity)
    (by norm_num)).trans_eq (by ring)

lemma planar_continuous (W : Slab) {D : ℝ} (hD : 0 < D) (h p T : ℝ) :
    ContinuousAt (fun d => W.planar d h p T) D := by
  simp_rw [planar_phase]
  have hp : Continuous (fun d => phase (p/h*(d-T))) := by unfold phase;fun_prop
  exact hp.continuousAt.mul ((W.planeAmplitude_smooth (z:=(D,p/h)) hD).continuousAt.comp
    (f:=fun d => (d,p/h)) (by fun_prop))

lemma spatial_movement {w : Foci} (hw : w ∈ Metric.closedBall z d) {y : Plane}
    (hy : y ∈ Metric.closedBall z.1 d) :
    (y,w.2) ∈ Metric.closedBall z d := by
  simp only [Metric.mem_closedBall,Prod.dist_eq] at hw hy ⊢
  exact max_le hy (max_le_iff.mp hw).2

lemma shift_bound (hg : ∀ w ∈ Metric.closedBall z d, ∀ t ∈ Icc (0:ℝ) 1, Good v (slide v w t))
    (W V : Slab) {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (T : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ w ∈ Metric.closedBall z d,
      ‖lineTest W V v (localWeight v f) T h w‖ ≤ C*h^k := by
  have h₀ : Regular (Metric.closedBall z d) (localWeight v f) := by
    intro a _
    have hh := cut_smooth
    change ContDiffAt ℝ ∞ (fun q : Foci × ℝ =>
      Complex.ofRealCLM (cut q.2) * f (translated q.1.1 v q.2)) a
    unfold translated
    fun_prop
  refine planar_pass (p:=p₁) (q:=p₂) W V (isCompact_closedBall ..)
    (left_regular hg) (right_regular hg)
    (fun w hw t ht => dist_pos.mpr (hg w hw t ht).1)
    (fun w hw t ht => dist_pos.mpr (hg w hw t ht).2.1)
    (fun _ _ => by unfold p₁;fun_prop) (fun _ _ => by unfold p₂;fun_prop)
    (fun w hw => (hg w hw 0 ⟨le_rfl,zero_le_one⟩).2.2.1)
    (fun w hw => (hg w hw 0 ⟨le_rfl,zero_le_one⟩).2.2.2.1)
    h₀ ?_ ?_ T k
  · intro w hw t ht
    filter_upwards [cut_flat t ht] with s hs
    simp only [localWeight,hs,Complex.ofReal_zero,zero_mul]
  intro w hw t ht
  have hh := hg w hw t ht
  rw [leg_slope _ _ _ hh.1 hh.2.1]
  exact hh.2.2.2.2

lemma shifted_cont (hg : ∀ w ∈ Metric.closedBall z d, ∀ t ∈ Icc (0:ℝ) 1,
    Good v (slide v w t)) {w : Foci} (hw : w ∈ Metric.closedBall z d)
    (W V : Slab) {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (T h : ℝ) :
    ContinuousOn (fun a : Plane × ℝ => integrand W V f T h w (translated a.1 v a.2))
      (Metric.closedBall z.1 d ×ˢ Icc 0 1) := by
  intro a ha
  have he := hg (a.1,w.2) (spatial_movement hw ha.1) a.2 ha.2
  have h₁ : 0 < dist (translated a.1 v a.2) w.2.1 := dist_pos.mpr he.1
  have h₂ : 0 < dist (translated a.1 v a.2) w.2.2.1 := dist_pos.mpr he.2.1
  have hc : ContinuousAt (fun q : Plane × ℝ => translated q.1 v q.2) a := by
    unfold translated;fun_prop
  exact (((hf.continuous.continuousAt.comp hc).mul ((planar_continuous W h₁ h (p₁ w) T).comp
    (f:=fun q : Plane × ℝ => dist (translated q.1 v q.2) w.2.1) (hc.dist continuousAt_const))).mul ((planar_continuous V h₂ h (p₂ w) T).comp
      (f:=fun q : Plane × ℝ => dist (translated q.1 v q.2) w.2.2.1) (hc.dist continuousAt_const))).continuousWithinAt

theorem interior_pass (hg : Good v z) (hv : ‖v‖ ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      Function.support f ⊆ Metric.closedBall z.1 (d/2) →
      ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
        ∀ w ∈ Metric.closedBall z d, ‖∫ y, integrand W V f T h w y‖ ≤ C*h^k := by
  obtain ⟨d,hd,hh⟩ := hg.window
  refine ⟨d,hd,fun W V f hf hsf T k => ?_⟩
  obtain ⟨C,hC,hc⟩ := shift_bound hh W V hf T k
  let B := Metric.closedBall z.1 d
  have hp := mass_pos
  refine ⟨C*volume.real B/cutMass,by positivity,fun h hu w hw => ?_⟩
  have hs : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y ∉ B, integrand W V f T h w (translated y (d • v) t) = 0 := by
    intro t ht y hy
    have he : f (translated y (d • v) t) = 0 := by
      by_contra hn
      have ha := hsf (show translated y (d • v) t ∈ Function.support f from hn)
      refine hy ((dist_triangle _ (translated y (d • v) t) _).trans ?_)
      exact (add_le_add (chart_shift hd hv y (Ioc_subset_Icc_self ht))
        (Metric.mem_closedBall.mp ha)).trans_eq (add_halves d)
    simp only [integrand,he,zero_mul]
  have ha (y : Plane) (hy : y ∈ B) :
      ‖∫ t in (0:ℝ)..1, (cut t:ℂ) * integrand W V f T h w (translated y (d • v) t)‖ ≤ C*h^k := by
    have he := hc h hu (y,w.2) (spatial_movement hw hy)
    simpa only [lineTest,p₁,p₂,integrand,localWeight,mul_assoc] using he
  exact (translated_bound (isCompact_closedBall ..) (shifted_cont hh hw W V hf T h) hs ha).trans_eq
    (by ring)

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
