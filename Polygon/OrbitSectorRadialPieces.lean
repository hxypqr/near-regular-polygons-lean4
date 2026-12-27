import Polygon.OrbitSectorRadialSplit
import Polygon.OrbitSectorPieces

/-! # Reconstruction of the three-dimensional pinned bridge after a cut -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def pack (z : Triple) : Space := WithLp.toLp 2 (z.1,Kernel.makePlane z.2)

lemma preserves : MeasurePreserving pack volume volume :=
  (WithLp.volume_preserving_toLp ℝ Plane).comp ((MeasurePreserving.id volume).prod Kernel.preserves)

lemma ext {x y : Space} (h₀ : x.ofLp.1 = y.ofLp.1) (h₁ : x.ofLp.2 0 = y.ofLp.2 0)
    (h₂ : x.ofLp.2 1 = y.ofLp.2 1) : x = y := by
  apply (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).injective
  refine Prod.ext h₀ ?_
  change x.ofLp.2 = y.ofLp.2
  ext i
  fin_cases i
  · exact h₁
  exact h₂

variable (c : Scalar.Cut)

def mid (h : ℝ) (u v z : Space) := c.b • u + c.a • v + sqrt (h*c.a*c.b) • z

lemma scaled_midpoint (γ : Other) :
    sqrt (c.a*c.b) • pack (midpoint c γ) = eval (looped γ) c.point := by
  have hp := sqrt_pos_of_pos (mul_pos c.ha c.hb)
  apply ext
  · exact mul_div_cancel₀ _ hp.ne'
  · change sqrt (c.a*c.b) * Scalar.midpoint c γ.2.1 =
      xy (scalarLoop γ.2.1 c.point) (scalarLoop γ.2.2 c.point) 0
    rw [xy_zero,Scalar.midpoint,mul_div_cancel₀ _ hp.ne']
  change sqrt (c.a*c.b) * Scalar.midpoint c γ.2.2 =
    xy (scalarLoop γ.2.1 c.point) (scalarLoop γ.2.2 c.point) 1
  rw [xy_one,Scalar.midpoint,mul_div_cancel₀ _ hp.ne']

lemma scaled_second (γ : Other) (t : Time) :
    sqrt c.b • eval (second c γ) t =
      eval (looped γ) (c.after t) - (1-t.val) • eval (looped γ) c.point := by
  apply ext
  · exact Scalar.loop_second c γ.1 t
  · change sqrt c.b * (planar (second c γ).2 t 0) =
      planar (looped γ).2 (c.after t) 0 - (1-t.val) * planar (looped γ).2 c.point 0
    simp only [planar_apply,xy_zero]
    exact Scalar.loop_second c γ.2.1 t
  change sqrt c.b * (planar (second c γ).2 t 1) =
    planar (looped γ).2 (c.after t) 1 - (1-t.val) * planar (looped γ).2 c.point 1
  simp only [planar_apply,xy_one]
  exact Scalar.loop_second c γ.2.2 t

lemma pinned_mid {h : ℝ} (hh : 0 < h) (u v : Space) (γ : Other) :
    pinned h u v (looped γ) c.point = mid c h u v (pack (midpoint c γ)) := by
  rw [pinned,mid,show c.point.val = c.a from rfl,show 1-c.a = c.b by linarith [c.total],
    mul_assoc h,sqrt_mul hh.le,mul_smul,scaled_midpoint]

lemma pinned_second {h : ℝ} (hh : 0 < h) (u v : Space) (γ : Other) (t : Time) :
    pinned h u v (looped γ) (c.after t) =
      pinned (h*c.b) (mid c h u v (pack (midpoint c γ))) v (second c γ) t := by
  rw [← pinned_mid c hh,pinned,pinned,pinned,sqrt_mul hh.le,mul_smul,scaled_second,
    show c.point.val = c.a from rfl,show (c.after t).val = c.a+c.b*t.val from rfl,
    show c.b = 1-c.a by linarith [c.total]]
  module

end Hinge.Tent.FourBridge.Radial
end Polygon
