import Polygon.OrbitSquareCoeffBounds

/-! # Exact expansion of the metric entries -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Physical Filter Topology
open scoped RealInnerProductSpace

variable {x : Params} {p : Plane} {t : ℝ}

lemma qrem (a : ℝ) (b c e : Plane → ℝ) (f : ℝ) (h : 1/2 ≤ detPoly x p t) :
    numerator a (b p) (c p) (e p) f (j₁ x p) (2*dilation x) t / detPoly x p t =
    a + t*b p + t^2*c p + t^3*rem x a b c e f t p := by
  have hh : detPoly x p t ≠ 0 := by linarith
  rw [rem,max_eq_right h,detPoly_eq]
  rw [detPoly_eq] at hh
  exact quotient _ _ _ _ _ _ _ _ _ _ hh

lemma coeff_x (h : 1/2 ≤ detPoly x p t) :
    (p12 x p t * p12 x p t + p22 x p t * p22 x p t) /
      detPoly x p t = 1 + t*xx₁ x p + t^2*xx₂ x p + t^3*rx x t p := by
  have he := xx_expansion (dilation x) (stretchAxis x) (shearAxis x)
    (bendX x) (bendY x) (axis₁ p) (axis₂ p) t
  exact (congrArg (· / detPoly x p t) he).trans
    (qrem 1 (xx₁ x) (xx₂ x) (xx₃ x) (xx₄ x) h)

lemma coeff_y (h : 1/2 ≤ detPoly x p t) :
    (p11 x p t * p11 x p t + p21 x p t * p21 x p t) /
      detPoly x p t = 1 + t*yy₁ x p + t^2*yy₂ x p + t^3*ry x t p := by
  have he := yy_expansion (dilation x) (stretchAxis x) (shearAxis x)
    (bendX x) (bendY x) (axis₁ p) (axis₂ p) t
  exact (congrArg (· / detPoly x p t) he).trans
    (qrem 1 (yy₁ x) (yy₂ x) (yy₃ x) (yy₄ x) h)

lemma coeff_z (h : 1/2 ≤ detPoly x p t) :
    -(p11 x p t * p12 x p t + p21 x p t * p22 x p t) /
      detPoly x p t = 0 + t*xy₁ x p + t^2*xy₂ x p + t^3*rz x t p := by
  have he := xy_expansion (dilation x) (stretchAxis x) (shearAxis x)
    (bendX x) (bendY x) (axis₁ p) (axis₂ p) t
  exact (congrArg (· / detPoly x p t) he).trans
    (qrem 0 (xy₁ x) (xy₂ x) (xy₃ x) (xy₄ x) h)

theorem expansion_entries (R : Body) (x : Params) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ R.pts,
      let A := column₁ (curve x t) p
      let B := column₂ (curve x t) p
      let J := density (curve x t) p
      ⟪B,B⟫ / J = 1 + t*xx₁ x p + t^2*xx₂ x p + t^3*rx x t p ∧
      -⟪A,B⟫ / J = 0 + t*xy₁ x p + t^2*xy₂ x p + t^3*rz x t p ∧
      ⟪A,A⟫ / J = 1 + t*yy₁ x p + t^2*yy₂ x p + t^3*ry x t p ∧
      J = 1 + t * dRem x t p := by
  filter_upwards [columns x,density_eq x,half R x] with t ht hd hh p hp
  dsimp only
  rw [(ht p).1,(ht p).2,hd p,frame_inner,frame_inner,frame_inner]
  exact ⟨coeff_x (hh p hp),coeff_z (hh p hp),coeff_y (hh p hp),det_rem x p t⟩

end Polygon.OrbitFactor.Quad.Weighted
