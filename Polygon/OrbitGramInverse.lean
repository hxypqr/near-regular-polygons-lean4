import Polygon.OrbitGramJacobian

/-! # Analytic inverse near the entire zero section and the density at the centre -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Gram
open Real Filter Topology
open scoped ContDiff
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ} {d : D}

variable {B : Field (D × Vec m) m} {A : D × Vec m → Vec m → Vec m}

structure Inverse (A : D × Vec m → Vec m → Vec m) (d : D)
    (g : D × Vec m → D × Vec m) : Prop where
  fixed : g (d,0) = (d,0)
  analytic : ContDiffAt ℝ ω g (d,0)
  left : ∀ᶠ v in 𝓝 (d,0), g (normal A v) = v
  right : ∀ᶠ v in 𝓝 (d,0), normal A (g v) = v
  jac : (fderiv ℝ g (d,0)).det * (fderiv ℝ (normal A) (d,0)).det = 1

theorem Square.inverse [FiniteDimensional ℝ D] (S : Square B (d,0) A)
    (H : Positive B (d,0)) : ∃ g, Inverse A d g := by
  let e := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ (normal A) (d,0)).toLinearMap (S.inj H)).toContinuousLinearEquiv
  have he : HasFDerivAt (normal A) (e : D × Vec m →L[ℝ] D × Vec m) (d,0) :=
    (S.analytic.differentiableAt (by simp)).hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := S.analytic.hasStrictFDerivAt' he hn
  let g := S.analytic.localInverse he hn
  refine ⟨g,?_,?_,hs.eventually_left_inverse,?_,?_⟩
  · simpa only [S.fixed] using S.analytic.localInverse_apply_image he hn
  · simpa only [S.fixed] using S.analytic.to_localInverse he hn
  · simpa only [S.fixed] using! hs.eventually_right_inverse
  · have hi : HasFDerivAt g (e.symm : D × Vec m →L[ℝ] D × Vec m) (d,0) := by
      simpa only [S.fixed] using! hs.to_localInverse.hasFDerivAt
    rw [hi.fderiv,he.fderiv]
    have heq : e.symm.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap =
        LinearMap.id := by ext x <;> simp
    change LinearMap.det e.symm.toLinearEquiv.toLinearMap *
      LinearMap.det e.toLinearEquiv.toLinearMap = 1
    rw [← LinearMap.det_comp,heq,LinearMap.det_id]

theorem Inverse.density [FiniteDimensional ℝ D] {g : D × Vec m → D × Vec m}
    (I : Inverse A d g) (S : Square B (d,0) A) (H : Positive B (d,0)) :
    0 < (matrix B (d,0)).det ∧
    |(fderiv ℝ g (d,0)).det| = (√(matrix B (d,0)).det)⁻¹ := by
  rw [← S.det_sq H,Real.sqrt_sq_eq_abs,← abs_inv,eq_inv_of_mul_eq_one_left I.jac]
  exact ⟨sq_pos_of_ne_zero (right_ne_zero_of_mul_eq_one I.jac),rfl⟩

end Polygon.Transfer.NormalForm.Sectors.Gram

