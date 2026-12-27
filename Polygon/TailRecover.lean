import Polygon.TailColumns

/-! A weak mode of the pulled-back pencil is a mode of the normalized
resolvent. The unit identity is used in one order only. -/
noncomputable section
namespace Polygon.Tail

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

def point (H : ℝ) (v : ℂ) (s : ℝ) := (H:ℂ) + (s:ℂ)*v

def recover (S : F ≃L[ℂ] F) (Y M : F →L[ℂ] F) : F →L[ℂ] F :=
  S.toContinuousLinearMap.comp (Y.comp (S.toContinuousLinearMap.comp M))

theorem recover_mode (φ : A →ₐ[ℂ] (F →L[ℂ] F)) (S : F ≃L[ℂ] F)
    (K M : F →L[ℂ] F) {a : A} (ha : IsUnit a)
    {H x s : ℝ} {v : ℂ} (hv : OnRay v) (hx : x ≠ H)
    (h : ∀ y, φ a y = S (K (S y) - point H v s • M (S y)))
    {w : F} (hw : K w = (x:ℂ) • M w) :
    recover S (φ (Ring.inverse a)) M w = (shift v (x-H) s)⁻¹ • w := by
  let r := shift v (x-H) s
  have hr : r ≠ 0 := shift_ne hv (sub_ne_zero.mpr hx) _
  have he : φ a (S.symm w) = r • S (M w) := by
    rw [h,S.apply_symm_apply,hw,← sub_smul,map_smul]
    have hh : (x:ℂ) - point H v s = r := by
      unfold r point shift
      rw [Complex.ofReal_sub]
      ring
    rw [hh]
  have hin : φ (Ring.inverse a) (φ a (S.symm w)) = S.symm w := by
    change (φ (Ring.inverse a) * φ a) (S.symm w) = _
    rw [← map_mul,Ring.inverse_mul_cancel _ ha,map_one]
    rfl
  rw [he,map_smul] at hin
  have hj := congrArg S hin
  rw [map_smul,S.apply_symm_apply] at hj
  change S (φ (Ring.inverse a) (S (M w))) = r⁻¹ • w
  exact (inv_smul_eq_iff₀ hr).mpr hj.symm |>.symm

end Polygon.Tail
