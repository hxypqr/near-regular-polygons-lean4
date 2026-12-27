import Polygon.OrbitSquareDomainGradient
import Polygon.OrbitSquareCoordPhysical

/-! Compatibility of the marked side axes and the spectral coordinates. -/

noncomputable section
namespace Polygon.Square.Domain
open Real Tangential Tail.Physical OrbitFactor.Quad.Physical
open scoped RealInnerProductSpace

variable {R : Body}

lemma frame_constant : c = √2 :=
  (sq_eq_sq₀ c_pos.le (Real.sqrt_nonneg 2)).mp
    (c_sq.trans (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm)

lemma face_frame (p : Plane) : face (π/4) p = ⟪p,frame 1 0⟫ := by
  simp [face, frame, frame_constant, PiLp.inner_apply, Fin.sum_univ_two,
    sin_pi_div_four, cos_pi_div_four]

lemma tangent_frame (p : Plane) : CornerRate.tangent (π/4) p = ⟪p,frame 0 1⟫ := by
  simp [CornerRate.tangent, face, frame, frame_constant, PiLp.inner_apply, Fin.sum_univ_two,
    cos_add_pi_div_two, sin_add_pi_div_two, sin_pi_div_four, cos_pi_div_four]

lemma X_frame (s t : ℝ) : X (frame s t) = s+1/2 := by
  simp [X,face_frame,frame_inner]

lemma Y_frame (s t : ℝ) : Y (frame s t) = t+1/2 := by
  simp [Y,tangent_frame,frame_inner]

theorem coords_frame (s t : ℝ) : coords (frame s t) = (s+1/2,t+1/2) := by
  rw [coords_apply,X_frame,Y_frame]

theorem frame_coords (p : Plane) : frame (X p - 1/2) (Y p - 1/2) = p := by
  apply coords.injective
  rw [coords_frame,sub_add_cancel,sub_add_cancel,coords_apply]

lemma dx_frame (v : H R) (p : Plane) : dx v p = ⟪v.val.val p,frame 1 0⟫ :=
  face_frame _

lemma dy_frame (v : H R) (p : Plane) : dy v p = ⟪v.val.val p,frame 0 1⟫ :=
  tangent_frame _

lemma frame_gradient (v : H R) (p : Plane) : frame (dx v p) (dy v p) = v.val.val p := by
  simpa only [X,Y,add_sub_cancel_right,dx,dy] using frame_coords (v.val.val p)

end Polygon.Square.Domain
