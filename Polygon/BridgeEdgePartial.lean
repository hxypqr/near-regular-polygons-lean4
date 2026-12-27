import Polygon.BridgeEdgeReflect

/-! # Uniform first and mixed partial derivative estimates on the side charts -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Set Filter Topology Metric Real
open scoped ContDiff RealInnerProductSpace

variable {c v w : Plane} {a b d L x y : ℝ} {f U : Plane → ℝ}

def pull (U : Plane → ℝ) (c v : Plane) (x y : ℝ) := U (frame c v (x,y))
def part (U : Plane → ℝ) (c v w : Plane) (x y : ℝ) := fderiv ℝ U (frame c v (x,y)) w

lemma partials (h : ContDiff ℝ ∞ U) (c v : Plane) (x y : ℝ) :
    HasDerivAt (fun t => pull U c v t y) (part U c v (turn v) x y) x ∧
    HasDerivAt (pull U c v x) (part U c v (-v) x y) y := by
  have H := frame_partial (c:=c) (v:=v) (x:=x) (y:=y) (h.differentiable (by simp) _)
  simp only [← InnerProductSpace.toDual_apply_apply,Strict.grad,
    LinearIsometryEquiv.apply_symm_apply] at H
  exact H

lemma part_cont (h : ContDiff ℝ ∞ U) (c v w : Plane) :
    Continuous (Function.uncurry (part U c v w)) :=
  ((h.continuous_fderiv (by simp)).comp (frame_cont c v)).clm_apply continuous_const

namespace Panel
variable (H : Panel f U c v a b d L)
include H

lemma vert (hl : 0 ≤ L) (hw : ‖w‖ = 1) (hx : x ∈ Icc a b) :
    Vertical (part U c v w x) d L := by
  refine ⟨?_,?_,?_⟩
  · intro y _
    have hd := (H.smooth.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by simp)
    exact ((hd _).comp y (show DifferentiableAt ℝ (fun z => frame c v (x,z)) y by
      unfold frame; fun_prop)).clm_apply (differentiableAt_const _)
  · intro y hy
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ U _).le_opNorm w).trans (by rw [hw,mul_one];exact H.first _ hx _ hy)
  intro y _
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' hl
  filter_upwards with z
  simpa only [frame_dist H.unit,Real.dist_eq,Real.norm_eq_abs] using!
    H.second w hw (frame c v (x,z)) (frame c v (x,y))

lemma reflected (hl : 0 ≤ L) {r : ℝ}
    (hs : ball edge r ⊆ Icc a b) : Reflected (pull U c v) r d L := by
  have hv : ‖-v‖ = 1 := by rw [norm_neg,H.unit]
  have he (x : ℝ) : (fun y => deriv (fun t => pull U c v t y) x) =
      part U c v (turn v) x := funext fun y => (partials H.smooth c v x y).1.deriv
  constructor
  · exact fun x hx => H.zero x (hs hx)
  · exact fun y _ x _ => (partials H.smooth c v x y).1.differentiableAt
  · exact fun x _ y _ => (partials H.smooth c v x y).2.differentiableAt
  · intro x hx y hy
    rw [he]
    exact (H.vert hl (turn_one H.unit) (hs hx)).diff y hy
  · intro x hx y hy
    rw [(partials H.smooth c v x y).2.deriv]
    exact (H.vert hl hv (hs hx)).bounded y hy
  intro x hx y hy
  rw [he]
  exact (H.vert hl (turn_one H.unit) (hs hx)).derivative y hy

lemma actual (hx : x ∈ Icc a b) (hy : y ∈ Ioc 0 d) :
    deriv (fun t => f (frame c v (t,y))) x = part U c v (turn v) x y ∧
    deriv (fun t => f (frame c v (x,t))) y = part U c v (-v) x y := by
  obtain ⟨h₁,h₂⟩ := partials H.smooth c v x y
  have hx' := ((frame_cont c v).comp (continuous_id.prodMk (continuous_const (y:=y)))).tendsto x
  have hy' := ((frame_cont c v).comp ((continuous_const (y:=x)).prodMk continuous_id)).tendsto y
  exact ⟨(h₁.congr_of_eventuallyEq (hx'.eventually (H.nearby x hx y hy).symm)).deriv,
    (h₂.congr_of_eventuallyEq (hy'.eventually (H.nearby x hx y hy).symm)).deriv⟩

end Panel

end SideKernel.Edge
end Polygon
