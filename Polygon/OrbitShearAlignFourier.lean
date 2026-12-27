import Polygon.MirrorFourier

/-! # Rotations and reflections of the angular Fourier multiplier -/
noncomputable section
namespace Polygon.Mirror
open ZMod AddChar Finset
variable {n : ℕ} [NeZero n]

lemma symbol_odd (k : ZMod n) : symbol (-k) = -symbol k := by
  have h := (stdAddChar.val_isUnit k).ne_zero
  rw [symbol,map_neg_eq_inv,← mul_div_mul_left _ _ h,mul_sub,mul_add,mul_inv_cancel₀ h,
    mul_one,symbol,← neg_div,neg_sub,add_comm (1:ℂ)]

lemma dft_displaced (f : ZMod n → ℂ) (a k : ZMod n) :
    dft (fun j => f (a+j)) k = stdAddChar (a*k) * dft f k := by
  simp only [dft_apply,mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ ?_
  intro j
  rw [Equiv.coe_addLeft,smul_eq_mul,smul_eq_mul,← mul_assoc,← map_add_eq_mul]
  congr 2
  ring

lemma dft_reflected (f : ZMod n → ℂ) (k : ZMod n) :
    dft (fun j => f (-j)) k = dft f (-k) := by
  simp only [dft_apply]
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ ?_
  intro j
  simp

theorem angular_displaced (η : ZMod n → ℝ) (a j : ZMod n) :
    angular (fun i => η (a+i)) j = angular η (a+j) := by
  have he : (fun i => (angular (fun l => η (a+l)) i : ℂ)) =
      (fun i => (angular η (a+i) : ℂ)) := by
    apply dft.injective
    funext k
    rw [angular_dft,dft_displaced (fun i => (η i : ℂ)) a,
      dft_displaced (fun i => (angular η i : ℂ)) a,angular_dft]
    ring
  exact Complex.ofReal_injective (congrFun he j)

theorem angular_reflected (η : ZMod n → ℝ) (j : ZMod n) :
    angular (fun i => -η (-i)) j = angular η (-j) := by
  have he : (fun i => (angular (fun l => -η (-l)) i : ℂ)) =
      (fun i => (angular η (-i) : ℂ)) := by
    apply dft.injective
    funext k
    rw [angular_dft,dft_reflected (fun i => (angular η i : ℂ)),angular_dft,symbol_odd]
    have hf : (fun i => ((-η (-i) : ℝ) : ℂ)) = -(fun i => (η (-i) : ℂ)) := by
      funext i
      simp
    rw [hf,map_neg,Pi.neg_apply,dft_reflected (fun i => (η i : ℂ))]
    ring
  exact Complex.ofReal_injective (congrFun he j)

theorem angular_mirrored (η : ZMod n → ℝ) (a j : ZMod n) :
    angular (fun i => -η (a-i)) j = angular η (a-j) := by
  simp only [sub_eq_add_neg]
  rw [angular_reflected (fun i => η (a+i)),angular_displaced]

end Polygon.Mirror

