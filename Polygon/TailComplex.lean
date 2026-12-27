import Polygon.Basic

/-! # Complexification of real energy and mass spaces

The norm is the product 2-norm. Thus completeness is inherited from the
two real copies with no separability requirement on the ambient space. -/
noncomputable section
namespace Polygon.Tail
open scoped InnerProductSpace ComplexConjugate
def CX (H : Type) := WithLp 2 (H × H)

namespace CX
variable {H : Type}

def make (x y : H) : CX H := WithLp.toLp 2 (x,y)
def re (x : CX H) : H := (WithLp.ofLp x).1
def im (x : CX H) : H := (WithLp.ofLp x).2

@[simp] lemma re_make (x y : H) : (make x y).re = x := rfl
@[simp] lemma im_make (x y : H) : (make x y).im = y := rfl
@[ext] lemma ext {x y : CX H} (h : x.re = y.re) (k : x.im = y.im) : x = y :=
  congrArg (WithLp.toLp 2) (Prod.ext h k : WithLp.ofLp x = WithLp.ofLp y)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

instance : NormedAddCommGroup (CX H) := inferInstanceAs (NormedAddCommGroup (WithLp 2 (H × H)))
instance [CompleteSpace H] : CompleteSpace (CX H) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (H × H)))

omit [InnerProductSpace ℝ H] in
section
@[simp] lemma re_zero : (0 : CX H).re = 0 := rfl
@[simp] lemma im_zero : (0 : CX H).im = 0 := rfl
@[simp] lemma re_add (x y : CX H) : (x+y).re = x.re+y.re := rfl
@[simp] lemma im_add (x y : CX H) : (x+y).im = x.im+y.im := rfl
lemma norm_sq (x : CX H) : ‖x‖^2 = ‖x.re‖^2 + ‖x.im‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (x : WithLp 2 (H × H))
end

instance : SMul ℂ (CX H) where
  smul a x := make (a.re • x.re - a.im • x.im) (a.re • x.im + a.im • x.re)

@[simp] lemma re_smul (a : ℂ) (x : CX H) : (a • x).re = a.re • x.re - a.im • x.im := rfl
@[simp] lemma im_smul (a : ℂ) (x : CX H) : (a • x).im = a.re • x.im + a.im • x.re := rfl

instance : Module ℂ (CX H) where
  one_smul x := by ext <;> simp
  zero_smul x := by ext <;> simp
  smul_zero x := by ext <;> simp
  smul_add a x y := by ext <;> simp <;> module
  add_smul a b x := by ext <;> simp <;> module
  mul_smul a b x := by ext <;> simp <;> module

def pair (x y : CX H) : ℂ :=
  ⟨⟪x.re,y.re⟫_ℝ + ⟪x.im,y.im⟫_ℝ, ⟪x.re,y.im⟫_ℝ - ⟪x.im,y.re⟫_ℝ⟩

lemma pair_self (x : CX H) : pair x x = (‖x‖^2 : ℝ) := by
  apply Complex.ext <;> simp only [pair,Complex.ofReal_re, Complex.ofReal_im, norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm x.im x.re, sub_self]

lemma symm (x y : CX H) : conj (pair y x) = pair x y := by
  apply Complex.ext <;> simp [pair,real_inner_comm y.re,real_inner_comm y.im]

lemma scale (x y : CX H) (a : ℂ) : pair (a • x) y = conj a * pair x y := by
  apply Complex.ext <;> simp [pair,inner_add_left,inner_sub_left,real_inner_smul_left] <;> ring

lemma norm_mul (a : ℂ) (x : CX H) : ‖a • x‖ = ‖a‖ * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  have e : pair (a • x) (a • x) = ↑(‖a‖^2 * ‖x‖^2 : ℝ) := by
    rw [scale,← symm x (a • x),scale,pair_self,map_mul,starRingEnd_self_apply,
      Complex.conj_ofReal,← mul_assoc,Complex.conj_mul',Complex.ofReal_mul]
    push_cast
    rfl
  rw [pair_self] at e
  exact Complex.ofReal_injective e

instance : InnerProductSpace ℂ (CX H) where
  norm_smul_le a x := (norm_mul a x).le
  inner := pair
  norm_sq_eq_re_inner x := by rw [pair_self]; rfl
  conj_inner_symm := symm
  add_left x y z := by apply Complex.ext <;> simp [pair,inner_add_left] <;> ring
  smul_left := scale

end CX
end Polygon.Tail
