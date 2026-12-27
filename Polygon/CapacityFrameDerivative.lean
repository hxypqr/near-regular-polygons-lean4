import Polygon.CapacityFrameVolume
import Polygon.StrictGreen

/-! The two physical derivatives of a trace multiplied by a cutoff. -/
noncomputable section
namespace Polygon.Capacity.Side
open Metric Filter Set
open scoped Topology RealInnerProductSpace

variable {c v : Plane}

lemma turn_one (hv : ‖v‖ = 1) : ‖turn v‖ = 1 := by
  have ht : ‖turn v‖^2 = ‖v‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,turn,add_comm]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht).trans hv

def axialCoord (c v p : Plane) : ℝ := edge + ⟪turn v,p-c⟫

lemma axialCoord_frame (hv : ‖v‖ = 1) (p : ℝ × ℝ) : axialCoord c v (frame c v p) = p.1 := by
  rw [axialCoord,frame,sub_right_comm,add_sub_cancel_left,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,turn_one hv,real_inner_comm v (turn v),
    turn_orthogonal]
  ring

lemma axes_expand (hv : ‖v‖ = 1) (w : Plane) :
    w = ⟪w,turn v⟫ • turn v - ⟪w,-v⟫ • v := by
  have hs : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h : ‖v‖^2 = 1 := by rw [hv]; norm_num
    simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] using h
  ext i
  fin_cases i <;> simp [turn,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
  · linear_combination -(w 0) * hs
  · linear_combination -(w 1) * hs

lemma frame_partial {f : Plane → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (frame c v (x,y))) :
    HasDerivAt (fun t => f (frame c v (t,y))) ⟪Strict.grad f (frame c v (x,y)),turn v⟫ x ∧
    HasDerivAt (fun t => f (frame c v (x,t))) ⟪Strict.grad f (frame c v (x,y)),-v⟫ y := by
  have h₁ : HasDerivAt (fun t => frame c v (t,y)) (turn v) x := by
    simpa [frame] using ((((hasDerivAt_id' x).sub_const edge).smul_const (turn v)).const_add c).sub_const (y • v)
  have h₂ : HasDerivAt (fun t => frame c v (x,t)) (-v) y := by
    simpa [frame] using ((hasDerivAt_id' y).smul_const v).const_sub (c + (x-edge) • turn v)
  rw [← InnerProductSpace.toDual_apply_apply,← InnerProductSpace.toDual_apply_apply,
    Strict.grad,LinearIsometryEquiv.apply_symm_apply]
  exact ⟨hf.hasFDerivAt.comp_hasDerivAt x h₁,hf.hasFDerivAt.comp_hasDerivAt y h₂⟩

lemma grad_trace (hv : ‖v‖ = 1) {η l : Plane → ℝ} {z : ℝ → ℝ} {x y : ℝ}
    (hl : DifferentiableAt ℝ l (frame c v (x,y)))
    (hη : DifferentiableAt ℝ η (frame c v (x,y))) (hz : DifferentiableAt ℝ z x)
    (he : ∀ᶠ p in 𝓝 (frame c v (x,y)), l p = η p * z (axialCoord c v p)) :
    Strict.grad l (frame c v (x,y)) =
      (⟪Strict.grad η (frame c v (x,y)),turn v⟫ * z x + η (frame c v (x,y)) * deriv z x) • turn v -
      (⟪Strict.grad η (frame c v (x,y)),-v⟫ * z x) • v := by
  have hx : Continuous (fun t => frame c v (t,y)) := (frame_cont c v).comp (continuous_id.prodMk continuous_const)
  have hy : Continuous (fun t => frame c v (x,t)) := (frame_cont c v).comp (continuous_const.prodMk continuous_id)
  rw [axes_expand hv (Strict.grad l _)]
  congr 2
  · apply (frame_partial hl).1.unique
    apply ((frame_partial hη).1.mul hz.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [(hx.tendsto x).eventually he] with t ht
    simpa [axialCoord_frame hv] using ht
  · apply (frame_partial hl).2.unique
    apply ((frame_partial hη).2.mul_const (z x)).congr_of_eventuallyEq
    filter_upwards [(hy.tendsto y).eventually he] with t ht
    simpa [axialCoord_frame hv] using ht

end Polygon.Capacity.Side
