import Polygon.Basic

/-! The inverse of a perturbation of the identity with Lipschitz constant
one half is obtained by the contraction mapping theorem. -/
noncomputable section
namespace Polygon.Tail.Fan
open scoped NNReal

lemma invert {f : Plane → Plane} (hf : LipschitzWith (1/2) f) :
    ∃ T : Plane ≃ Plane, LipschitzWith (1+1/2) T ∧ LipschitzWith 2 T.symm ∧
      ∀ x, T x = x + f x := by
  let t (x : Plane) := x + f x
  have ha : LipschitzWith (1+1/2) t := LipschitzWith.id.add hf
  have hl (x y : Plane) : dist x y ≤ 2 * dist (t x) (t y) := by
    have h := hf.dist_le_mul x y
    have he : x-y = (t x-t y) - (f x-f y) := by unfold t; abel
    have hh := norm_sub_le (t x-t y) (f x-f y)
    rw [← he] at hh
    simp only [dist_eq_norm] at h ⊢
    norm_num at h
    linarith
  have hi : Function.Injective t := by
    intro x y h
    have hh := hl x y
    rw [h,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  have hs : Function.Surjective t := by
    intro y
    let g (x : Plane) := y-f x
    have hc : ContractingWith (1/2) g := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      simpa only [g,dist_sub_left] using hf.dist_le_mul x z
    let x := ContractingWith.fixedPoint g hc
    have he : y - f x = x := hc.fixedPoint_isFixedPt
    exact ⟨x,(sub_eq_iff_eq_add.mp he).symm⟩
  let T := Equiv.ofBijective t ⟨hi,hs⟩
  refine ⟨T,ha,LipschitzWith.of_dist_le_mul (fun x y => ?_),fun _ => rfl⟩
  have h : dist (T.symm x) (T.symm y) ≤ 2 * dist (T (T.symm x)) (T (T.symm y)) :=
    hl _ _
  simpa using h

end Polygon.Tail.Fan
