import Polygon.CapacityBesselPolar
import Polygon.CapacityBesselParametric

/-! Separation of variables as a consequence of the classical polar
equation, without assuming that the solution is represented by a series. -/

noncomputable section
namespace Polygon.Capacity.Bessel.Polar
open Arc Real Set Filter Topology MeasureTheory

variable {u : ℝ → ℝ → ℝ} {ν τ r : ℝ}

lemma cont_u (h : Polar ν τ u) :
    ContinuousOn (Function.uncurry u) (Ioo 0 1 ×ˢ Icc 0 π) :=
  h.continuous.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))

lemma angular (h : Polar ν τ u) (hr : r ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    Arc.moment (dt (dt u) r) n = -((n+1:ℕ):ℝ)^2 * Arc.moment (u r) n :=
  Arc.angular_moment (section_cont h.cont_u hr) (section_cont h.cont_dt hr)
    (section_cont h.cont_dtt hr)
    (fun _ ht => dt_has ((h.regular _ hr _ (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num)))
    (fun _ ht => dt_has ((h.dt_regular hr (Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero))
    (h.left _ hr) (h.right _ hr) n

lemma projected (h : Polar ν τ u) (hr : r ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    r^2 * Arc.moment (dr (dr u) r) n + r * Arc.moment (dr u r) n +
      ν^2 * Arc.moment (dt (dt u) r) n + τ*r^2 * Arc.moment (u r) n = 0 := by
  have hi {w : ℝ → ℝ → ℝ} (hw : ContinuousOn (Function.uncurry w) (Ioo 0 1 ×ˢ Icc 0 π)) (a : ℝ) :
      IntervalIntegrable (fun t => a * (w r t * basis n t)) volume 0 π :=
    (((section_cont hw hr).mul (continuous_basis n).continuousOn).intervalIntegrable_of_Icc
      pi_pos.le).const_mul a
  have e₁ := hi h.cont_drr (r^2)
  have e₂ := hi h.cont_dr r
  have e₃ := hi h.cont_dtt (ν^2)
  have e₄ := hi h.cont_u (τ*r^2)
  unfold Arc.moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add e₁ e₂, ← intervalIntegral.integral_add (e₁.add e₂) e₃,
    ← intervalIntegral.integral_add ((e₁.add e₂).add e₃) e₄]
  trans ∫ _t in (0:ℝ)..π, (0:ℝ)
  · apply BesselSector.integral_eq pi_pos.le
    intro t ht
    dsimp
    linear_combination basis n t * h.equation _ hr _ ht
  · simp

lemma moment_hasDeriv (h : Polar ν τ u) (hr : r ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    HasDerivAt (fun x => Arc.moment (u x) n) (Arc.moment (dr u r) n) r :=
  moment_deriv h.cont_u h.cont_dr
    (fun _ hx _ ht => dr_has ((h.regular _ hx _ ht).differentiableAt (by norm_num))) hr n

lemma dr_moment_hasDeriv (h : Polar ν τ u) (hr : r ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    HasDerivAt (fun x => Arc.moment (dr u x) n) (Arc.moment (dr (dr u) r) n) r :=
  moment_deriv h.cont_dr h.cont_drr
    (fun _ hx _ ht => dr_has ((h.dr_regular hx ht).differentiableAt one_ne_zero)) hr n

theorem radial (h : Polar ν τ u) (n : ℕ) :
    Radial (((n:ℝ)+1)*ν) τ (fun r => Arc.coeff (u r) n) := by
  refine ⟨(moment_cont h.continuous n).div_const (π/2),?_,
    fun _ hr => ((h.moment_hasDeriv hr n).div_const (π/2)).differentiableAt,?_⟩
  · have he : EqOn (u 0) (fun _ => 0) (Icc 0 π) := fun t ht => h.tip t ht
    rw [Arc.coeff,moment_congr he]
    simp [Arc.moment]
  · intro x hx
    have hh := ((hasDerivAt_id' x).fun_mul ((h.dr_moment_hasDeriv hx n).div_const (π/2)))
    have he : (fun r => r * deriv (fun y => Arc.coeff (u y) n) r) =ᶠ[𝓝 x]
        fun r => r * (Arc.moment (dr u r) n / (π/2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact congrArg (y * ·) ((h.moment_hasDeriv hy n).div_const (π/2)).deriv
    have hp := h.projected hx n
    rw [h.angular hx,Nat.cast_add,Nat.cast_one] at hp
    have hx' := hx.1.ne'
    convert! hh.congr_of_eventuallyEq he using 1
    unfold Arc.coeff
    field_simp
    linear_combination -hp

end Polygon.Capacity.Bessel.Polar
