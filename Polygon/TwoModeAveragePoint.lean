import Polygon.Strip

/-! # Localizing a smooth trial by a translated one-dimensional cutoff
The planar covector norm is polarized using the real Riesz isometry.
The derivative of the cutoff is taken only along the height direction. -/

noncomputable section
namespace Polygon.Trials.Slab
open Real Set MeasureTheory
open scoped ContDiff

def localized (x v : Plane) (φ : ℝ → ℝ) (u : Plane → ℝ) (a : ℝ) :=
  (φ ∘ (fun p => height x v p - a)) * u

variable (x v : Plane) {φ : ℝ → ℝ} {u : Plane → ℝ}

lemma height_smooth (a : ℝ) : ContDiff ℝ ∞ (fun p => height x v p - a) := by
  have he : height x v = (innerSL ℝ v) ∘ (fun p : Plane => p - x) := rfl
  rw [he]
  fun_prop

theorem localized_smooth (hs : ContDiff ℝ ∞ φ) (hu : Smooth u) (a : ℝ) :
    Smooth (localized x v φ u a) :=
  ⟨(hs.comp (height_smooth x v a)).mul hu.cd,hu.cp.mul_left⟩

theorem localized_support (φ : ℝ → ℝ) (u : Plane → ℝ) (a : ℝ) :
    tsupport (localized x v φ u a) ⊆ tsupport u := tsupport_mul_subset_right

theorem localized_height {l : ℝ} (hi : tsupport φ ⊆ Ioo 0 l)
    (u : Plane → ℝ) (a : ℝ) (p : Plane) (hp : p ∈ tsupport (localized x v φ u a)) :
    height x v p ∈ Ioo a (a+l) := by
  have he : p ∈ tsupport (φ ∘ (fun p => height x v p - a)) := tsupport_mul_subset_left hp
  have h : height x v p - a ∈ Ioo 0 l :=
    hi (tsupport_comp_subset_preimage φ (height_smooth x v a).continuous he)
  exact ⟨sub_pos.mp h.1,by linarith [h.2]⟩

lemma polarize (hv : ‖v‖ = 1) (A : Plane →L[ℝ] ℝ) (a b : ℝ) :
    ‖a • A + b • innerSL ℝ v‖^2 = ‖A‖^2*a^2 + b^2 + 2*A v*(a*b) := by
  let e := InnerProductSpace.toDual ℝ Plane
  have h : a • A + b • innerSL ℝ v = e (a • e.symm A + b • v) := by
    rw [map_add,map_smul,map_smul,e.apply_symm_apply]
    rfl
  rw [h,e.norm_map,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,e.symm.norm_map,hv,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,
    mul_pow,sq_abs,sq_abs]
  rw [show inner ℝ (e.symm A) v = A v from InnerProductSpace.toDual_symm_apply]
  ring

theorem pointwise_energy (hv : ‖v‖ = 1) (hs : ContDiff ℝ ∞ φ) (hu : Smooth u)
    (a : ℝ) (p : Plane) :
    ‖fderiv ℝ (localized x v φ u a) p‖^2 =
      ‖fderiv ℝ u p‖^2 * (φ (height x v p - a))^2 +
      (u p)^2 * (deriv φ (height x v p - a))^2 +
      (2 * fderiv ℝ u p v * u p) * (φ (height x v p - a) * deriv φ (height x v p - a)) := by
  have hd := ((hs.differentiable (by simp) (height x v p - a)).hasDerivAt).comp_hasFDerivAt p
    ((height_deriv x v p).sub_const a)
  rw [localized,fderiv_mul hd.differentiableAt (hu.cd.differentiable (by simp) p),
    hd.fderiv,smul_smul,polarize v hv,Function.comp_apply]
  ring

end Polygon.Trials.Slab
