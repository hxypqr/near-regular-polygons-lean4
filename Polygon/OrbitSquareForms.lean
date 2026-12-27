import Polygon.OrbitSquareFormsBundle

/-! The square's coefficient form and its integral representation. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical
open scoped RealInnerProductSpace
variable {R : Body} {w₁ w₂ w₃ w₄ : Plane → ℝ}

lemma weighted_product {f g w : Plane → ℝ} (hw : ContinuousOn w R.pts)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p => w p * f p * g p) (volume.restrict R.pts) := by
  simp only [mul_assoc]
  exact IntegrableOn.continuousOn_mul hw (hf.integrable_mul hg).integrableOn R.compact

set_option maxHeartbeats 700000 in
theorem squareForm_apply (h₁ : ContinuousOn w₁ R.pts) (h₂ : ContinuousOn w₂ R.pts)
    (h₃ : ContinuousOn w₃ R.pts) (h₄ : ContinuousOn w₄ R.pts) (F G : H R) :
    squareForm R h₁ h₂ h₃ h₄ F G =
      ∫ p in R.pts, w₁ p * dx F p * dx G p + w₂ p * (dx F p * dy G p + dy F p * dx G p) +
        w₃ p * dy F p * dy G p + w₄ p * embed R F p * embed R G p := by
  change ⟪squareMultiplier h₁ (projectX R F),projectX R G⟫ +
    (⟪squareMultiplier h₂ (projectX R F),projectY R G⟫ +
      ⟪squareMultiplier h₂ (projectY R F),projectX R G⟫) +
    ⟪squareMultiplier h₃ (projectY R F),projectY R G⟫ +
    ⟪squareMultiplier h₄ (embed R F),embed R G⟫ = _
  have hxx := weighted_product h₁ (dx_L2 F) (dx_L2 G)
  have hxy := weighted_product h₂ (dx_L2 F) (dy_L2 G)
  have hyx := weighted_product h₂ (dy_L2 F) (dx_L2 G)
  have hyy := weighted_product h₃ (dy_L2 F) (dy_L2 G)
  have hw := weighted_product h₄ (Lp.memLp (embed R F)) (Lp.memLp (embed R G))
  have he (V : H R) : ⇑(embed R V) =ᵐ[volume] ⇑(embed R V) := Filter.EventuallyEq.rfl
  rw [multiplier_pair h₁ (projectX_ae F) (projectX_ae G),
    multiplier_pair h₂ (projectX_ae F) (projectY_ae G),
    multiplier_pair h₂ (projectY_ae F) (projectX_ae G),
    multiplier_pair h₃ (projectY_ae F) (projectY_ae G),multiplier_pair h₄ (he F) (he G),
    ← integral_add hxy hyx,← integral_add hxx (hxy.fun_add hyx),
    ← integral_add (hxx.fun_add (hxy.fun_add hyx)) hyy,
    ← integral_add ((hxx.fun_add (hxy.fun_add hyx)).fun_add hyy) hw]
  apply integral_congr_ae
  filter_upwards with p
  ring

theorem squareForm_symm (h₁ : ContinuousOn w₁ R.pts) (h₂ : ContinuousOn w₂ R.pts)
    (h₃ : ContinuousOn w₃ R.pts) (h₄ : ContinuousOn w₄ R.pts) (F G : H R) :
    squareForm R h₁ h₂ h₃ h₄ F G = squareForm R h₁ h₂ h₃ h₄ G F := by
  rw [squareForm_apply,squareForm_apply]
  apply integral_congr_ae
  filter_upwards with p
  ring

end Polygon.Square.Domain
