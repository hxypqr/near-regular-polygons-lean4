import Polygon.BridgeGroundSign
import Polygon.BridgeGroundExtension
import Polygon.BridgeFourSupport

/-! # Strict sign of the ground mode at every interior point

The killed kernel is positive between any two interior points because
the standard path has the origin in its support and the straight chord
lies in the open body. The ground mode is therefore nowhere zero. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open MeasureTheory ProbabilityTheory Real Filter Topology Set Tail.Physical Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {K : Body} {x y : Plane}

theorem killed_pos {t : ℝ} (ht : 0 < t) (hx : x ∈ interior K.pts)
    (hy : y ∈ interior K.pts) : 0 < killed K t x y := by
  haveI : IsGaussian standardReal := standardReal_spec.gaussian
  haveI : IsGaussian standard := by unfold standard; infer_instance
  have hm : (∫ p, id p ∂standard) = 0 := Tight.centered_prod standardReal_spec.mean_path
  have ho : IsOpen (survives K t x y) :=
    (open_survives K t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => ((x,y),p))
  refine mul_pos (by positivity) (Hinge.Tent.FourBridge.gaussian_open hm ho ?_)
  intro u
  have h := K.convex.interior hx hy (sub_nonneg.mpr u.property.2) u.property.1
    (sub_add_cancel 1 u.val)
  rw [planar.map_zero,show pin (0:BridgePath) u = 0 by simp [pin],smul_zero,add_zero,
    show x + u.val • (y-x) = (1-u.val) • x + u.val • y by module]
  exact h

lemma ground_exists (K : Body) : ∃ p : Plane, pointMode K 0 p ≠ 0 := by
  by_contra! h
  apply (on_mass K).ne_zero 0
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
  filter_upwards [pointMode_ae K 0] with p hp
  exact hp.symm.trans (h p)

theorem ground_ne (hx : x ∈ interior K.pts) : pointMode K 0 x ≠ 0 := by
  intro hz
  obtain ⟨p,hp⟩ := ground_exists K
  let c := pointMode K 0 p
  let F (y : Plane) := c * (killed K 1 x y * e K 0 y)
  have hi : Integrable F volume :=
    ((e_L1 K 0).bdd_mul (c:=1/(4*π*1)) (measurable_row K 1 x).aestronglyMeasurable
      (ae_of_all _ fun y => upper K one_pos x y)).const_mul _
  have hn : 0 ≤ᵐ[volume] F := by
    filter_upwards [pointMode_ae K 0] with y hy
    change 0 ≤ c * (killed K 1 x y * e K 0 y)
    rw [← hy,mul_left_comm]
    exact mul_nonneg (pos_kernel K one_pos _ _) (ground_product K p y)
  have hz' : (∫ y, F y) = 0 := by
    let D := (Classical.choice (evolution K)).rows
    unfold F
    rw [integral_const_mul,← D.coeff_eq 0 one_pos,D.pointwise 0 one_pos]
    change c * (_ * pointMode K 0 x) = 0
    rw [hz,mul_zero,mul_zero]
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz'
  apply (on_mass K).ne_zero 0
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
  filter_upwards [he,Strict.vanish (modePair_H0 K 0)] with y hy hy'
  by_cases h : y ∈ interior K.pts
  · change c * (killed K 1 x y * e K 0 y) = 0 at hy
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hp)).resolve_left
      (killed_pos one_pos hx h).ne'
  exact hy' h

theorem ground_product_pos (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) :
    0 < pointMode K 0 x * pointMode K 0 y :=
  lt_of_le_of_ne (ground_product K x y) (mul_ne_zero (ground_ne hx) (ground_ne hy)).symm

end CornerRate.Kernel
end Polygon
