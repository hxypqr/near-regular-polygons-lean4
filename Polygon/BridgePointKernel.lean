import Polygon.BridgePointwise

/-! # The heat kernel series at prescribed spatial points -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {K : Body} (D : Rows K) {s t : ℝ}

theorem Rows.pointwise_kernel (ht : 0 < t) (x y : Plane) :
    HasSum (fun j => exp (-t * eigen K j) * (D.mode j x * D.mode j y)) (killed K t x y) := by
  have hxy : ⟪embed K (D.row (t/2) x),embed K (D.row (t/2) y)⟫ = killed K t x y := by
    have h := reproduces K _ (half_pos ht) _ (half_pos ht) x y
    rw [add_halves] at h
    rw [L2.inner_def,← h]
    refine integral_congr_ae ?_
    filter_upwards [D.represents _ (half_pos ht) x,D.represents _ (half_pos ht) y] with z hx hy
    rw [Real.inner_apply,← hx,← hy]
  rw [← hxy]
  refine (mass_parseval _ _).congr_fun fun i => ?_
  symm
  change D.coeff i (t/2) x * D.coeff i (t/2) y = _
  rw [D.pointwise i (half_pos ht),D.pointwise i (half_pos ht),mul_mul_mul_comm,← exp_add,
    show -(t/2)*eigen K i + -(t/2)*eigen K i = -t*eigen K i by ring]

def pointMode (K : Body) : ℕ → Plane → ℝ :=
  (Classical.choice (evolution K)).rows.mode

theorem pointMode_ae (K : Body) (j : ℕ) : pointMode K j =ᵐ[volume] ⇑(e K j) :=
  (Classical.choice (evolution K)).rows.mode_ae j

theorem pointwise_diagonal (K : Body) (x : Plane) (ht : 0 < t) :
    HasSum (fun j => exp (-t * eigen K j) * (pointMode K j x)^2)
      ((1/(4*π*t)) * Construction.standard.real (survives K t x x)) := by
  simpa only [pointMode,killed,dist_self,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,
    sq] using (Classical.choice (evolution K)).rows.pointwise_kernel ht x x

end Polygon.CornerRate.Kernel
