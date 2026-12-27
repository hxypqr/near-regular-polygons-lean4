import Polygon.TailComplex

/-! Complexifying arbitrary bounded real maps and their isomorphisms. -/
noncomputable section
namespace Polygon.Tail.CX
open scoped InnerProductSpace

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [InnerProductSpace ℝ H] in
section
def realPart (x : H) : CX H := make x 0

@[simp] lemma re_realPart (x : H) : (realPart x).re = x := rfl
@[simp] lemma im_realPart (x : H) : (realPart x).im = 0 := rfl

end

@[simp] lemma realPart_smul (a : ℝ) (x : H) : realPart (a • x) = (a:ℂ) • realPart x := by
  ext <;> simp only [re_smul, im_smul, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, re_realPart, im_realPart, sub_zero, smul_zero, add_zero]

@[simp] lemma pairing (x y : H) :
    ⟪realPart x,realPart y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  change pair _ _ = _
  apply Complex.ext <;> simp [pair]

def lift (T : H →L[ℝ] G) : CX H →L[ℂ] CX G :=
  LinearMap.mkContinuous {
    toFun := fun x => make (T x.re) (T x.im)
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro a x; ext <;> simp } ‖T‖ (by
      intro x
      change ‖make (T x.re) (T x.im)‖ ≤ _
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sq,mul_pow,norm_sq,mul_add]
      simp only [re_make,im_make]
      have h (y : H) : ‖T y‖^2 ≤ ‖T‖^2 * ‖y‖^2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
      exact add_le_add (h _) (h _))

@[simp] lemma lift_real (T : H →L[ℝ] G) (x : H) :
    lift T (realPart x) = realPart (T x) := by
  change make _ (T 0) = _
  rw [map_zero]
  rfl

@[simp] lemma lift_re (T : H →L[ℝ] G) (x : CX H) : (lift T x).re = T x.re := rfl
@[simp] lemma lift_im (T : H →L[ℝ] G) (x : CX H) : (lift T x).im = T x.im := rfl

def equiv (U : H ≃L[ℝ] G) : CX H ≃L[ℂ] CX G where
  toLinearMap := (lift U.toContinuousLinearMap).toLinearMap
  invFun := lift U.symm.toContinuousLinearMap
  left_inv := by
    intro x
    change lift _ (lift _ x) = x
    ext <;> simp
  right_inv := by
    intro x
    change lift _ (lift _ x) = x
    ext <;> simp
  continuous_toFun := (lift U.toContinuousLinearMap).continuous
  continuous_invFun := (lift U.symm.toContinuousLinearMap).continuous

@[simp] lemma equiv_real (U : H ≃L[ℝ] G) (x : H) :
    equiv U (realPart x) = realPart (U x) := lift_real U.toContinuousLinearMap x

end Polygon.Tail.CX
