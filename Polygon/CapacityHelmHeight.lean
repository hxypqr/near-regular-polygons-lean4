import Polygon.CapacityHelmLift

/-! Integration by parts in the extra coordinate of the harmonic lift. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff

def slope (r : ℝ) (p : Space) := (-2*p.2/r^2)*g (a r p)

lemma axis_deriv (r : ℝ) (y : Plane) (s : ℝ) :
    HasDerivAt (fun t => a r (y,t)) (-2*s/r^2) s := by
  have ht := (((((hasDerivAt_id' s).pow 2).const_add (‖y‖^2)).div_const (r^2)).const_sub 1)
  convert! ht using 1
  ring

lemma bump_deriv (r : ℝ) (y : Plane) (s : ℝ) :
    HasDerivAt (fun t => bump r (y,t)) (slope r (y,s)) s := by
  simpa only [bump,slope,mul_comm,Function.comp_def] using
    (glue_deriv _).comp s (axis_deriv r y s)

lemma slope_deriv (r : ℝ) (y : Plane) (s : ℝ) :
    HasDerivAt (fun t => slope r (y,t)) (vertical r (y,s)) s := by
  have ht := (((hasDerivAt_id' s).const_mul (-2)).div_const (r^2)).mul
    ((g_deriv _).comp s (axis_deriv r y s))
  convert! ht using 1
  simp only [vertical,Function.comp_apply]
  ring

lemma vert_int {r : ℝ} (_hr : 0 < r) {u : ℝ → ℝ} (hu : Continuous u)
    {v : Space → ℝ} (hv : Continuous v) (ho : ∀ p : Space, r ≤ ‖p‖ → v p = 0) (y : Plane) :
    Integrable (u * (fun s => v (y,s))) := by
  apply (hu.mul (hv.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.mul_left
  apply (isCompact_closedBall (0:ℝ) r).of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ isClosed_closedBall
  intro s hs
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_ge fun h => hs (ho (y,s) (by rw [Prod.norm_def];exact h.trans (le_max_right _ _)))

lemma axis_integral {Λ r : ℝ} (hΛ : 0 ≤ Λ) (hr : 0 < r) (y : Plane) :
    (∫ s, height Λ s * vertical r (y,s)) = Λ * ∫ s, height Λ s * bump r (y,s) := by
  have hc : Continuous (height Λ) := continuous_iff_continuousAt.mpr fun s => (height_deriv _ s).continuousAt
  have hb : Integrable (height Λ * (fun s => bump r (y,s))) :=
    vert_int hr hc (cont_bump r) (fun _ hp => (outside hr hp).1) y
  have hv : Integrable (height Λ * (fun s => vertical r (y,s))) :=
    vert_int hr hc (cont_vertical r) (fun _ hp => by
      simp [vertical,(outside hr hp).2.1,(outside hr hp).2.2]) y
  have hs : Integrable (height Λ * (fun s => slope r (y,s))) :=
    vert_int hr hc (v:=slope r) (((continuous_const.mul continuous_snd).div_const _).mul
      (hg.continuous.comp (ha r).continuous))
      (fun _ hp => by rw [slope,(outside hr hp).2.1,mul_zero]) y
  have hi : Integrable ((fun s => √Λ*height Λ s) * (fun s => slope r (y,s))) := by
    simpa only [Pi.mul_def,mul_assoc] using hs.const_mul (√Λ)
  have hj : Integrable ((fun s => √Λ*height Λ s) * (fun s => bump r (y,s))) := by
    simpa only [Pi.mul_def,mul_assoc] using hb.const_mul (√Λ)
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => height_deriv Λ s) (fun s _ => slope_deriv r y s) hv hi hs]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => height_deriv Λ s) (fun s _ => bump_deriv r y s) hs hj hb]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  nlinarith [congrArg (fun u => u * ∫ s, height Λ s * bump r (y,s)) (sq_sqrt hΛ)]

end Polygon.Strict.Helm.Lift
