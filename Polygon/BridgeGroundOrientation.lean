import Polygon.BridgeGroundPositive
import Polygon.BridgeCornerAmplitude

/-! # Orientation of the first mode and nonvanishing first angular coefficient -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open Set Real

theorem ground_orientation (K : Body) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ x ∈ interior K.pts, 0 < c * pointMode K 0 x := by
  obtain ⟨y,hy⟩ := K.inside
  rcases (ground_ne hy).lt_or_gt with h|h
  · refine ⟨-1,by norm_num,fun x hx => ?_⟩
    have hn : pointMode K 0 x < 0 :=
      lt_of_not_ge fun ht => (ground_product_pos hy hx).not_ge (mul_nonpos_of_nonpos_of_nonneg h.le ht)
    simpa using hn
  refine ⟨1,by norm_num,fun x hx => ?_⟩
  simpa using pos_of_mul_pos_right (ground_product_pos hy hx) h.le

end CornerRate.Kernel

namespace SideKernel
open Set Real Capacity CornerRate.Kernel

variable {K : Body} {f : Plane → ℝ} {S : Bessel.Chart}

theorem Extension.amplitude_ne (h : Extension K 0 f) (hs : Corner.Fits K S)
    (h₁ : eigen K 0 * S.ρ^2 ≤ 1) : S.amplitude f (eigen K 0) ≠ 0 := by
  let H := h.classical hs
  let T := H.sector (eigen_pos K 0).le h₁
  obtain ⟨c,hc,hp⟩ := ground_orientation K
  have hpos (t : ℝ) (ht : t ∈ Ioo 0 π) : 0 < c * T.trace t := by
    unfold T
    rw [H.trace _ _ t (Ioo_subset_Icc_self ht),← mul_div_assoc,h.equal (hs.arc _ ht)]
    exact div_pos (hp _ (hs.arc _ ht)) (Real.rpow_pos_of_pos S.radius_pos _)
  have hm : 0 < c * Arc.moment T.trace 0 := by
    simp only [Arc.moment,Arc.basis,zero_add,Nat.cast_one,one_mul]
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [← mul_assoc]
    refine intervalIntegral.integral_pos pi_pos
      ((continuous_const.mul T.continuous).mul continuous_sin).continuousOn ?_ ?_
    · intro t ht
      rcases ht.2.eq_or_lt with rfl|hlt
      · simp
      exact (mul_pos (hpos t ⟨ht.1,hlt⟩) (sin_pos_of_pos_of_lt_pi ht.1 hlt)).le
    let hz : π/2 ∈ Ioo 0 π := ⟨half_pos pi_pos,half_lt_self pi_pos⟩
    exact ⟨π/2,Ioo_subset_Icc_self hz,mul_pos (hpos _ hz) (sin_pos_of_pos_of_lt_pi hz.1 hz.2)⟩
  rw [← H.leading_eq (eigen_pos K 0).le h₁,Dirichlet.leading,Arc.coeff]
  refine div_ne_zero (div_ne_zero (right_ne_zero_of_mul hm.ne') (half_pos pi_pos).ne') ?_
  have hb := (T.expansion.arc_factor 0).1
  simp only [Nat.cast_zero,zero_add,one_mul] at hb
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/3) hb).ne'

end SideKernel
end Polygon
