import Polygon.OrbitSectorSplitDef

/-! # Exact reconstruction in a scalar bridge split -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable (c : Cut)

lemma loop_first (γ : RPath) (t : Time) :
    sqrt c.a * scalarLoop (c.first γ) t =
      scalarLoop γ (c.before t) - t.val * scalarLoop γ c.point := by
  have hp := sqrt_pos_of_pos c.ha
  have hs : c.before start = start := Subtype.ext (mul_zero _)
  have he : c.before finish = c.point := c.before_end
  simp only [scalarLoop_apply,c.first_apply,he,hs]
  rw [show (c.before t).val = c.a*t.val from rfl,show c.point.val = c.a from rfl]
  field_simp
  ring

lemma loop_second (γ : RPath) (t : Time) :
    sqrt c.b * scalarLoop (c.second γ) t =
      scalarLoop γ (c.after t) - (1-t.val) * scalarLoop γ c.point := by
  have hp := sqrt_pos_of_pos c.hb
  have hs : c.after start = c.point := by
    apply Subtype.ext
    change c.a + c.b * 0 = c.a
    simp
  have he : c.after finish = finish := c.after_end
  simp only [scalarLoop_apply,c.second_apply,he,hs]
  have hv : (c.after t).val = c.a + c.b*t.val := rfl
  rw [hv,show c.point.val = c.a from rfl]
  field_simp
  linear_combination t.val * (γ finish - γ start) * c.total

lemma pinned_mid (h a b : ℝ) (hh : 0 < h) (γ : RPath) :
    pinned h a b (scalarLoop γ) c.point = mid c h a b (midpoint c γ) := by
  have hp := sqrt_pos_of_pos (mul_pos c.ha c.hb)
  rw [pinned,mid,midpoint,show c.point.val = c.a from rfl,
    show 1-c.a = c.b by linarith [c.total],mul_assoc h,sqrt_mul hh.le,mul_assoc,
    mul_div_cancel₀ _ hp.ne']

lemma pinned_first (h a b : ℝ) (hh : 0 < h) (γ : RPath) (t : Time) :
    pinned h a b (scalarLoop γ) (c.before t) =
      pinned (h*c.a) a (mid c h a b (midpoint c γ)) (scalarLoop (c.first γ)) t := by
  rw [← pinned_mid _ _ _ _ hh,pinned,pinned,pinned,sqrt_mul hh.le,mul_assoc (sqrt h),
    loop_first,show c.point.val = c.a from rfl,show (c.before t).val = c.a*t.val from rfl]
  ring

lemma pinned_second (h a b : ℝ) (hh : 0 < h) (γ : RPath) (t : Time) :
    pinned h a b (scalarLoop γ) (c.after t) =
      pinned (h*c.b) (mid c h a b (midpoint c γ)) b (scalarLoop (c.second γ)) t := by
  rw [← pinned_mid _ _ _ _ hh,pinned,pinned,pinned,sqrt_mul hh.le,mul_assoc (sqrt h),
    loop_second,show c.point.val = c.a from rfl,show (c.after t).val = c.a+c.b*t.val from rfl]
  linear_combination t.val * (b-a) * c.total

end Hinge.Tent.FourBridge.Scalar
end Polygon
