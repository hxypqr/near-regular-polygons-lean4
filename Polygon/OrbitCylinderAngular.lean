import Polygon.MirrorFourier

/-! # Two-step cancellation for the angular multiplier

Writing the multiplier as a difference two edges apart makes the
cancellation work for both parities of the number of vertices.
-/
noncomputable section
namespace Polygon.Mirror.Cylinder
open ZMod AddChar Finset
variable {n : ℕ} [NeZero n]

private lemma shift_char (j k : ZMod n) :
    stdAddChar (-(j*k)) = stdAddChar k * stdAddChar (-((j+1)*k)) := by
  have h : -(j*k) = k + -((j+1)*k) := by ring
  exact (congrArg stdAddChar h).trans (stdAddChar.map_add_eq_mul _ _)

private lemma shift_term (f : ZMod n → ℂ) (k j : ZMod n) :
    stdAddChar (-(j*k)) • f (j+1) = stdAddChar k * (stdAddChar (-((j+1)*k)) • f (j+1)) := by
  simp only [smul_eq_mul, shift_char j k, mul_assoc]

lemma dft_shift (f : ZMod n → ℂ) (k : ZMod n) :
    dft (fun j => f (j+1)) k = stdAddChar k * dft f k := by
  simp only [dft_apply, mul_sum]
  let g (j : ZMod n) := stdAddChar k * (stdAddChar (-(j*k)) • f j)
  exact (sum_congr (s₁ := univ) rfl (fun j _ => shift_term f k j)).trans
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) g)


lemma factor_two (z : ℂ) :
    (z*z - 1) * ((z+1)^2)⁻¹ = (z-1) / (z+1) := by
  by_cases h : z+1 = 0
  · simp [h]
  field_simp
  ring

def advance (f : ZMod n → ℂ) (j : ZMod n) := f (j+1)

lemma transform_advance (f : ZMod n → ℂ) (k : ZMod n) :
    dft (advance f) k = stdAddChar k * dft f k := dft_shift f k

theorem angular_second (η : ZMod n → ℝ) :
    ∃ W : ZMod n → ℝ, ∀ j, angular η j = W (j+1+1) - W j := by
  let h := fun k : ZMod n => ((stdAddChar k + 1)^2)⁻¹ * dft (fun j => (η j : ℂ)) k
  let F := dft.symm h
  have he : (fun j => (angular η j : ℂ)) = advance (advance F) - F := by
    apply dft.injective
    funext k
    rw [angular_dft,map_sub,Pi.sub_apply,transform_advance (advance F),transform_advance F]
    have hf : dft F = h := dft.apply_symm_apply _
    rw [hf,symbol,← factor_two]
    unfold h
    ring
  refine ⟨fun j => (F j).re,fun j => ?_⟩
  simpa [advance] using congrArg Complex.re (congrFun he j)

/-- The residual is the angular mode at frequency n/2, when it exists. -/
def residual (η : ZMod n → ℝ) (j : ZMod n) :=
  η j - η (j+1) + (angular η j + angular η (j+1))

theorem alternating_residual (η : ZMod n → ℝ) : Alternating (residual η) := by
  let u (j : ZMod n) : ℂ := η j
  let v (j : ZMod n) : ℂ := angular η j
  let r := (u - advance u) + (v + advance v)
  have h : advance r = -r := by
    apply dft.injective
    funext k
    rw [transform_advance, map_neg, Pi.neg_apply]
    unfold r
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, transform_advance]
    have hv : dft v k = symbol k * dft u k := angular_dft η k
    rw [hv, symbol]
    by_cases hq : stdAddChar k + 1 = 0
    · rw [show stdAddChar k = -1 by linear_combination hq]
      ring
    field_simp
    ring
  intro j
  apply Complex.ofReal_injective
  simpa [advance, r, u, v, residual] using congrFun h j

end Polygon.Mirror.Cylinder

