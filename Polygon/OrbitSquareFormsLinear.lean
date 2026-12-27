import Polygon.OrbitSquareFormsPerturbation

/-! Coefficient calculus for the weak bilinear forms on a square. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical
open scoped RealInnerProductSpace
variable {R : Body} {w₁ w₂ w₃ w₄ t₁ t₂ t₃ t₄ : Plane → ℝ}

theorem squareForm_integrable (h₁ : ContinuousOn w₁ R.pts) (h₂ : ContinuousOn w₂ R.pts)
    (h₃ : ContinuousOn w₃ R.pts) (h₄ : ContinuousOn w₄ R.pts) (F G : H R) :
    Integrable (fun p => w₁ p * dx F p * dx G p +
      w₂ p * (dx F p * dy G p + dy F p * dx G p) +
      w₃ p * dy F p * dy G p + w₄ p * embed R F p * embed R G p) (volume.restrict R.pts) :=
  (((weighted_product h₁ (dx_L2 F) (dx_L2 G)).fun_add
    (IntegrableOn.continuousOn_mul h₂ (integrable_cross F G) R.compact)).fun_add
      (weighted_product h₃ (dy_L2 F) (dy_L2 G))).fun_add
        (weighted_product h₄ (Lp.memLp (embed R F)) (Lp.memLp (embed R G)))

theorem squareForm_add (h₁ : ContinuousOn w₁ R.pts) (h₂ : ContinuousOn w₂ R.pts)
    (h₃ : ContinuousOn w₃ R.pts) (h₄ : ContinuousOn w₄ R.pts)
    (k₁ : ContinuousOn t₁ R.pts) (k₂ : ContinuousOn t₂ R.pts)
    (k₃ : ContinuousOn t₃ R.pts) (k₄ : ContinuousOn t₄ R.pts) (F G : H R) :
    squareForm R (h₁.add k₁) (h₂.add k₂) (h₃.add k₃) (h₄.add k₄) F G =
      squareForm R h₁ h₂ h₃ h₄ F G + squareForm R k₁ k₂ k₃ k₄ F G := by
  rw [squareForm_apply,squareForm_apply,squareForm_apply,
    ← integral_add (squareForm_integrable h₁ h₂ h₃ h₄ F G)
      (squareForm_integrable k₁ k₂ k₃ k₄ F G)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.add_apply]
  ring

theorem squareForm_mul (c : ℝ) (h₁ : ContinuousOn w₁ R.pts) (h₂ : ContinuousOn w₂ R.pts)
    (h₃ : ContinuousOn w₃ R.pts) (h₄ : ContinuousOn w₄ R.pts) (F G : H R) :
    squareForm R ((continuousOn_const (c:=c)).mul h₁) ((continuousOn_const (c:=c)).mul h₂)
      ((continuousOn_const (c:=c)).mul h₃) ((continuousOn_const (c:=c)).mul h₄) F G =
      c * squareForm R h₁ h₂ h₃ h₄ F G := by
  rw [squareForm_apply,squareForm_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.mul_apply]
  ring

lemma square_mass (F G : H R) : ⟪embed R F,embed R G⟫ =
    ∫ p in R.pts, embed R F p * embed R G p := by
  have hz : (embed R F,F.val.val) ∈ Strict.H0 R := F.property
  rw [L2.inner_def,← integral_indicator R.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards [Strict.vanish hz] with p hp
  rw [Real.inner_apply]
  by_cases h : p ∈ R.pts
  · rw [indicator_of_mem h]
  have h₀ : embed R F p = 0 := hp (fun hi => h (interior_subset hi))
  rw [indicator_of_notMem h,h₀,zero_mul]

end Polygon.Square.Domain
