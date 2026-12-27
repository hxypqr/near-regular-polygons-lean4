import Polygon.OrbitSquareAffineForm
import Polygon.CapacityMultiplier

/-! Multiplication by a coefficient continuous only on the square and
the two projected weak gradients, realized in whole-plane L². -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical Real Tangential
open scoped RealInnerProductSpace
variable {R : Body} {w : Plane → ℝ}

private lemma multiplier_exists (hw : ContinuousOn w R.pts) :
    ∃ T : M →L[ℝ] M, ∀ F : M, ∀ᵐ p ∂volume, T F p = R.pts.indicator w p * F p := by
  obtain ⟨C,hC⟩ := R.compact.exists_bound_of_continuousOn hw
  have hm : AEStronglyMeasurable (R.pts.indicator w) volume :=
    (aestronglyMeasurable_indicator_iff R.compact.measurableSet).mpr
      (hw.integrableOn_compact R.compact).aestronglyMeasurable
  obtain ⟨T,_,ht⟩ := Capacity.Dirichlet.pointwise_map
    (fun p (x : ℝ) => R.pts.indicator w p * x) (max 0 C) (le_max_left ..)
    (fun F => hm.mul (Lp.memLp F).aestronglyMeasurable)
    (fun _ _ _ => mul_add ..) (fun _ _ _ => mul_left_comm ..) (by
      intro p x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      by_cases hp : p ∈ R.pts
      · rw [indicator_of_mem hp]
        exact (hC p hp).trans (le_max_right ..)
      rw [indicator_of_notMem hp,norm_zero]
      exact le_max_left ..)
  exact ⟨T,ht⟩

def squareMultiplier (hw : ContinuousOn w R.pts) : M →L[ℝ] M :=
  (multiplier_exists hw).choose

lemma squareMultiplier_ae (hw : ContinuousOn w R.pts) (F : M) :
    ∀ᵐ p ∂volume, squareMultiplier hw F p = R.pts.indicator w p * F p :=
  (multiplier_exists hw).choose_spec F

lemma squareMultiplier_bound (hw : ContinuousOn w R.pts) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p ∈ R.pts, |w p| ≤ C) (F : M) :
    ‖squareMultiplier hw F‖ ≤ C * ‖F‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [squareMultiplier_ae hw F] with p hp
  rw [hp,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h' : p ∈ R.pts
  · rw [indicator_of_mem h',Real.norm_eq_abs]
    exact h p h'
  rw [indicator_of_notMem h',norm_zero]
  exact hC

/-- Components of the zero-extended weak gradient. -/
def projectionL (R : Body) (L : Plane →L[ℝ] ℝ) : H R →L[ℝ] M :=
  let grad : H R →L[ℝ] Strict.Vector := (Capacity.Dirichlet.space R).subtypeL.comp
    (Capacity.Dirichlet.domain R R).subtypeL
  (L.compLpL 2 volume).comp grad

def projectX (R : Body) := projectionL R (face (π/4)).toContinuousLinearMap
def projectY (R : Body) := projectionL R (CornerRate.tangent (π/4)).toContinuousLinearMap

lemma projectX_ae (F : H R) : ⇑(projectX R F) =ᵐ[volume] dx F :=
  (face (π/4)).toContinuousLinearMap.coeFn_compLpL F.val.val

lemma projectY_ae (F : H R) : ⇑(projectY R F) =ᵐ[volume] dy F :=
  (CornerRate.tangent (π/4)).toContinuousLinearMap.coeFn_compLpL F.val.val

lemma projectX_bound (F : H R) : ‖projectX R F‖ ≤ ‖F‖ := by
  change ‖projectX R F‖ ≤ ‖F.val.val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [projectX_ae F] with p hp
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hp,Real.norm_eq_abs,sq_abs,dx,← CornerRate.frame_norm (π/4)]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma projectY_bound (F : H R) : ‖projectY R F‖ ≤ ‖F‖ := by
  change ‖projectY R F‖ ≤ ‖F.val.val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [projectY_ae F] with p hp
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hp,Real.norm_eq_abs,sq_abs,dy,← CornerRate.frame_norm (π/4)]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma multiplier_pair (hw : ContinuousOn w R.pts) {F G : M} {f g : Plane → ℝ}
    (hf : ⇑F =ᵐ[volume] f) (hg : ⇑G =ᵐ[volume] g) :
    ⟪squareMultiplier hw F,G⟫ = ∫ p in R.pts, w p * f p * g p := by
  rw [L2.inner_def,← integral_indicator R.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards [squareMultiplier_ae hw F,hf,hg] with p hp h₁ h₂
  rw [Real.inner_apply,hp,h₁,h₂,indicator_mul_left,indicator_mul_left]

end Polygon.Square.Domain
