import Polygon.CapacityFrameDerivative
import Polygon.CapacityFrameEnergy

/-! Recover the Cartesian gradient norm from two derivatives
along orthogonal curves of prescribed speeds. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter
open scoped Topology RealInnerProductSpace

lemma path_components {p v w : Plane} {x y : ℝ → Plane} {f : Plane → ℝ}
    {r θ : ℝ} (hp : x r = p) (hq : y θ = p)
    (hr : 0 < r) (hv : ‖v‖ = 1)
    (hx : HasDerivAt x v r) (hy : HasDerivAt y (r • turn v) θ)
    (hf : DifferentiableAt ℝ f p)
    (h₁ : HasDerivAt (f ∘ x) (w 0) r) (h₂ : HasDerivAt (f ∘ y) (r*w 1) θ) :
    ‖fderiv ℝ f p‖ = ‖w‖ := by
  have h₃ := h₁.unique (hf.hasFDerivAt.comp_hasDerivAt_of_eq r hx hp.symm)
  have h₄ := h₂.unique (hf.hasFDerivAt.comp_hasDerivAt_of_eq θ hy hq.symm)
  rw [map_smul,smul_eq_mul] at h₄
  have ht : ⟪Strict.grad f p,turn v⟫ = w 1 := by
    rw [← InnerProductSpace.toDual_apply_apply,Strict.grad,LinearIsometryEquiv.apply_symm_apply]
    exact (mul_left_cancel₀ hr.ne' h₄).symm
  have hz : ⟪Strict.grad f p,-v⟫ = -w 0 := by
    rw [inner_neg_right,← InnerProductSpace.toDual_apply_apply,Strict.grad,
      LinearIsometryEquiv.apply_symm_apply,h₃]
  rw [← Strict.grad_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [axes_expand hv (Strict.grad f p),norm_axes hv,ht,hz,neg_sq,
    EuclideanSpace.real_norm_sq_eq w,Fin.sum_univ_two,add_comm]

end Polygon.Capacity.Side
