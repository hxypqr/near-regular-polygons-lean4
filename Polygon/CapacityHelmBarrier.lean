import Polygon.StrictGreen

/-! An exponential annular barrier with strictly positive Laplacian. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff

def profile (z : Plane) (a : ℝ) (p : Plane) := exp (-a * ‖p-z‖^2)
def barrier (z : Plane) (a R m : ℝ) (p : Plane) :=
  m * (profile z a p - exp (-a * R^2))

lemma profile_deriv (z : Plane) (a : ℝ) (p : Plane) :
    HasFDerivAt (profile z a)
      (profile z a p • (-a • (2 • innerSL ℝ (p-z)) : Plane →L[ℝ] ℝ)) p := by
  have hd := (((hasFDerivAt_id (𝕜:=ℝ) p).sub_const z).norm_sq.const_mul (-a)).exp
  rw [ContinuousLinearMap.comp_id] at hd
  exact hd

lemma profile_axis (z : Plane) (a : ℝ) (i : Fin 2) (p : Plane) :
    D i (profile z a) p = profile z a p * (-2*a * inner ℝ (axis i) (p-z)) := by
  rw [D,(profile_deriv _ _ _).fderiv]
  simp only [smul_apply,add_apply,innerSL_apply_apply,smul_eq_mul,two_smul,
    real_inner_comm (axis i)]
  ring

lemma profile_second (z : Plane) (a : ℝ) (i : Fin 2) (p : Plane) :
    D i (D i (profile z a)) p =
      profile z a p * (4*a^2*((p-z) i)^2 - 2*a) := by
  have h₂ : HasFDerivAt (fun y => inner ℝ (axis i) (y-z)) (innerSL ℝ (axis i)) p := by
    have h := (innerSL ℝ (axis i)).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const z)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  rw [show D i (profile z a) =
    fun q => profile z a q * (-2*a * inner ℝ (axis i) (q-z)) from funext (profile_axis _ _ _),D]
  change fderiv ℝ (profile z a * (fun q => -2*a * inner ℝ (axis i) (q-z))) p (axis i) = _
  rw [((profile_deriv z a p).mul (h₂.const_mul (-2*a))).fderiv]
  simp [axis,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left,two_smul]
  ring

lemma profile_diff (z : Plane) (a : ℝ) : ContDiff ℝ ∞ (profile z a) :=
  (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ))).exp

lemma barrier_diff (z : Plane) (a R m : ℝ) : ContDiff ℝ ∞ (barrier z a R m) := by
  exact contDiff_const.mul ((profile_diff _ _).sub contDiff_const)

lemma barrier_lap (z : Plane) (a R m : ℝ) (p : Plane) :
    lap (barrier z a R m) p = m * profile z a p * (4*a) * (a*‖p-z‖^2-1) := by
  have h (i : Fin 2) : D i (barrier z a R m) = fun q => m * D i (profile z a) q := by
    funext q
    rw [D,D]
    exact congrArg (fun T : Plane →L[ℝ] ℝ => T (axis i)) (((profile_deriv z a q).sub_const
      (exp (-a*R^2))).const_mul m).fderiv |>.trans (by rw [(profile_deriv _ _ _).fderiv];rfl)
  have hu : ContDiff ℝ ∞ (profile z a) := profile_diff _ _
  have h' (i : Fin 2) :
      D i (D i (barrier z a R m)) p = m * D i (D i (profile z a)) p := by
    have ht : Differentiable ℝ (D i (profile z a)) :=
      ((hu.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
        contDiff_const).differentiable (by simp)
    rw [h,D,((ht p).hasFDerivAt.const_mul m).fderiv]
    rfl
  rw [lap,Pi.add_apply,h',h',profile_second,profile_second,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  ring

end Polygon.Strict.Helm
