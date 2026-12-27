import Polygon.TailLineOps

/-! S Y S acts on Hilbert-Schmidt matrices with norm at most ‖Y‖
when S and point evaluation are contractions. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

def scaledOp (S : F ≃L[ℂ] F) (Y : Operators F) : Operators F :=
  S.toContinuousLinearMap.comp (Y.comp S.toContinuousLinearMap)

lemma scaled_apply (S : F ≃L[ℂ] F) (Y : Operators F) (x : F) :
    scaledOp S Y x = S (Y (S x)) := rfl

lemma scaled_bound (S : F ≃L[ℂ] F) (Y : Operators F)
    (hs : ‖S.toContinuousLinearMap‖ ≤ 1) :
    ‖scaledOp S Y‖ ≤ ‖Y‖ := by
  unfold scaledOp
  refine (opNorm_comp_le _ _).trans ?_
  apply le_trans (mul_le_mul hs (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one)
  rw [one_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (norm_nonneg Y)

structure Scale (F A : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedRing A] [NormedAlgebra ℂ A] where
  φ : Bool → ℝ → A →ₐ[ℂ] Operators F
  S : Bool → ℝ → F ≃L[ℂ] F
  point_bound : ∀ q s Y, ‖φ q s Y‖ ≤ ‖Y‖
  point_cont : ∀ q Y, Continuous (fun s => φ q s Y)
  contract : ∀ q s, ‖(S q s).toContinuousLinearMap‖ ≤ 1
  cont : ∀ q, Continuous (fun s => (S q s).toContinuousLinearMap)

namespace Scale
variable (P : Scale F A)

def linear (q : Bool) (s : ℝ) : A →ₗ[ℂ] Operators F where
  toFun Y := scaledOp (P.S q s) (P.φ q s Y)
  map_add' X Y := by
    ext x
    simp [scaled_apply]
  map_smul' c Y := by
    ext x
    simp [scaled_apply]

lemma linear_bound (q : Bool) (s : ℝ) (Y : A) : ‖P.linear q s Y‖ ≤ ‖Y‖ :=
  (scaled_bound _ _ (P.contract q s)).trans (P.point_bound q s Y)

def ops : LineOps F A where
  atPoint q s := (P.linear q s).mkContinuous 1 (fun Y => by
    rw [one_mul]
    exact P.linear_bound q s Y)
  continuous q Y := (P.cont q).clm_comp ((P.point_cont q Y).clm_comp (P.cont q))
  norm := P.linear_bound

end Scale
end Polygon.Tail
