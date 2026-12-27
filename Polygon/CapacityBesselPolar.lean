import Polygon.CapacityBesselAngular

/-! Classical Helmholtz data in normalized polar coordinates.
Only continuous extension, C² regularity away from the vertex and
the reference arc, the equation, and the Dirichlet conditions occur. -/

noncomputable section
namespace Polygon.Capacity.Bessel
open Real Set Topology Filter

def dr (u : ℝ → ℝ → ℝ) (r t : ℝ) := fderiv ℝ (Function.uncurry u) (r,t) (1,0)
def dt (u : ℝ → ℝ → ℝ) (r t : ℝ) := fderiv ℝ (Function.uncurry u) (r,t) (0,1)

/-- The normalized angle is the physical angle times ν and the
normalized radius is the physical radius divided by the arc radius. -/
structure Polar (ν τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 π)
  regular : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 π,
    ContDiffAt ℝ 2 (Function.uncurry u) (r,t)
  tip : ∀ t ∈ Icc 0 π, u 0 t = 0
  left : ∀ r ∈ Ioo (0:ℝ) 1, u r 0 = 0
  right : ∀ r ∈ Ioo (0:ℝ) 1, u r π = 0
  equation : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo 0 π,
    r^2 * dr (dr u) r t + r * dr u r t + ν^2 * dt (dt u) r t + τ*r^2 * u r t = 0

variable {u : ℝ → ℝ → ℝ} {ν τ r t : ℝ}

lemma dr_has (h : DifferentiableAt ℝ (Function.uncurry u) (r,t)) :
    HasDerivAt (fun x => u x t) (dr u r t) r :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun x => (x,t)) r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))

lemma dt_has (h : DifferentiableAt ℝ (Function.uncurry u) (r,t)) :
    HasDerivAt (u r) (dt u r t) t :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun x => (r,x)) t
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))

namespace Polar

lemma dr_regular (h : Polar ν τ u) (hr : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc 0 π) :
    ContDiffAt ℝ 1 (Function.uncurry (dr u)) (r,t) :=
  ((h.regular _ hr _ ht).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1:ℝ),(0:ℝ))))

lemma dt_regular (h : Polar ν τ u) (hr : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc 0 π) :
    ContDiffAt ℝ 1 (Function.uncurry (dt u)) (r,t) :=
  ((h.regular _ hr _ ht).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((0:ℝ),(1:ℝ))))

lemma cont_dr (h : Polar ν τ u) :
    ContinuousOn (Function.uncurry (dr u)) (Ioo 0 1 ×ˢ Icc 0 π) :=
  fun _ hp => (h.dr_regular hp.1 hp.2).continuousAt.continuousWithinAt

lemma cont_dt (h : Polar ν τ u) :
    ContinuousOn (Function.uncurry (dt u)) (Ioo 0 1 ×ˢ Icc 0 π) :=
  fun _ hp => (h.dt_regular hp.1 hp.2).continuousAt.continuousWithinAt

lemma cont_drr (h : Polar ν τ u) :
    ContinuousOn (Function.uncurry (dr (dr u))) (Ioo 0 1 ×ˢ Icc 0 π) := by
  intro p hp
  have hc := (h.dr_regular hp.1 hp.2).fderiv_right (m := 0) (by norm_num)
  exact (hc.clm_apply (contDiffAt_const (c := ((1:ℝ),(0:ℝ))))).continuousAt.continuousWithinAt

lemma cont_dtt (h : Polar ν τ u) :
    ContinuousOn (Function.uncurry (dt (dt u))) (Ioo 0 1 ×ˢ Icc 0 π) := by
  intro p hp
  have hc := (h.dt_regular hp.1 hp.2).fderiv_right (m := 0) (by norm_num)
  exact (hc.clm_apply (contDiffAt_const (c := ((0:ℝ),(1:ℝ))))).continuousAt.continuousWithinAt

end Polar
end Polygon.Capacity.Bessel
