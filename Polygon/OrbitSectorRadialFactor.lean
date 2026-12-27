import Polygon.OrbitSectorRadialDensity

/-! # Composition of the three-dimensional Gaussian transition densities -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction

variable (c : Scalar.Cut) {h : ℝ}

private lemma scalar_plus (hh : 0 < h) (a b z : ℝ) :
    Scalar.g (h*c.a) (a-(c.b*a+c.a*b+sqrt (h*c.a*c.b)*z)) *
    Scalar.g (h*c.b) ((c.b*a+c.a*b+sqrt (h*c.a*c.b)*z)-b) * sqrt (h*c.a*c.b) =
      Scalar.g h (a-b) * Scalar.g 1 z := by
  have he := Scalar.factor c hh a b (-z)
  have hz : Scalar.g 1 (-z) = Scalar.g 1 z := by simp only [Scalar.g,neg_sq]
  simpa only [Scalar.mid,mul_neg,sub_neg_eq_add,hz] using he

lemma factor (hh : 0 < h) (u v z : Space) :
    g (h*c.a) (u-mid c h u v z) * g (h*c.b) (mid c h u v z-v) * sqrt (h*c.a*c.b)^3 =
      g h (u-v) * g 1 z := by
  let w := mid c h u v z
  let σ := sqrt (h*c.a*c.b)
  have h₀ : Scalar.g (h*c.a) (u-w).ofLp.1 * Scalar.g (h*c.b) (w-v).ofLp.1 * σ =
      Scalar.g h (u-v).ofLp.1 * Scalar.g 1 z.ofLp.1 :=
    scalar_plus c hh u.ofLp.1 v.ofLp.1 z.ofLp.1
  have hi (i : Fin 2) : Scalar.g (h*c.a) ((u-w).ofLp.2 i) * Scalar.g (h*c.b) ((w-v).ofLp.2 i) * σ =
      Scalar.g h ((u-v).ofLp.2 i) * Scalar.g 1 (z.ofLp.2 i) :=
    scalar_plus c hh (u.ofLp.2 i) (v.ofLp.2 i) (z.ofLp.2 i)
  change g (h*c.a) (u-w) * g (h*c.b) (w-v) * σ^3 = _
  rw [g_xyz,g_xyz (h*c.b),g_xyz h,g_xyz 1]
  calc
    _ = (Scalar.g (h*c.a) (u-w).ofLp.1 * Scalar.g (h*c.b) (w-v).ofLp.1 * σ) *
        ((Scalar.g (h*c.a) ((u-w).ofLp.2 0) * Scalar.g (h*c.b) ((w-v).ofLp.2 0) * σ) *
         (Scalar.g (h*c.a) ((u-w).ofLp.2 1) * Scalar.g (h*c.b) ((w-v).ofLp.2 1) * σ)) := by ring
    _ = _ := by rw [h₀,hi 0,hi 1]; ring

lemma mid_integral (hh : 0 < h) (u v : Space) (f : Space → ℝ) :
    (∫ w, f w) = ∫ z, sqrt (h*c.a*c.b)^3 * f (mid c h u v z) := by
  have hp := sqrt_pos_of_pos (mul_pos (mul_pos hh c.ha) c.hb)
  rw [integral_const_mul]
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x => f (c.b • u+c.a • v+x)) _ (hR:=hp.le)
  simp only [dim,smul_eq_mul,integral_add_left_eq_self] at he
  unfold mid
  rw [he,mul_inv_cancel_left₀ (by positivity)]

end Hinge.Tent.FourBridge.Radial
end Polygon
