import Polygon.OrbitCyclicFactors

/-! # Physical arm sign corrections in a cyclic permutation -/
noncomputable section
namespace Polygon.OrbitMark.Closing.CyclicArms
open Transfer Real

variable {n : ℕ}

def flipArg (b : Bool) (z : ℝ) : ℝ := if b then -z else z
def parity (b : Bool) : ℝ := if b then -1 else 1

lemma cone_neg (x : ℝ) : cone n (-x) = cone n x := by
  simp [cone,mul_neg,neg_div,cos_neg]

lemma diffraction_right (x y : ℝ) :
    diffraction n x (-y) = -diffraction n x y := by
  rw [diffraction,sub_neg_eq_add,← sub_eq_add_neg,diffraction,neg_sub]

lemma diffraction_left (x y : ℝ) :
    diffraction n (-x) y = -diffraction n x y := by
  rw [diffraction,show -x-y = -(x+y) by ring,show -x+y = -(x-y) by ring,
    cone_neg,cone_neg,diffraction,neg_sub]

lemma diffraction_flip (b c : Bool) (x y : ℝ) :
    diffraction n (flipArg b x) (flipArg c y) =
      parity b * parity c * diffraction n x y := by
  cases b <;> cases c <;> simp [flipArg,parity,diffraction_left,diffraction_right]

lemma cycle_flip {ι : Type} [Fintype ι] (σ : ι ≃ ι) (negIn negOut : ι → Bool)
    (incoming outgoing : ι → ℝ) :
    (∏ i, diffraction n (flipArg (negIn i) (incoming i))
      (flipArg (negOut (σ i)) (outgoing (σ i)))) =
    (∏ i, parity (negIn i) * parity (negOut i)) *
    ∏ i, diffraction n (incoming i) (outgoing (σ i)) := by
  simp_rw [diffraction_flip]
  simp only [Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i => parity (negOut i))]

lemma signed_arms {ι : Type} [Fintype ι] (σ : ι ≃ ι) (isSide s : ι → Bool)
    (incoming outgoing : ι → ℝ) :
    (∏ i, diffraction n (flipArg (s i) (incoming i))
      (flipArg (if isSide (σ i) then !(s (σ i)) else s (σ i)) (outgoing (σ i)))) =
    (∏ i, if isSide i then (-1 : ℝ) else 1) *
    ∏ i, diffraction n (incoming i) (outgoing (σ i)) := by
  rw [cycle_flip σ s (fun i => if isSide i then !(s i) else s i) incoming outgoing]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases h : isSide i <;> cases he : s i <;> norm_num [parity]

lemma actual_side (b : Bool) (u : ℝ) :
    (flipArg (!b) (depart n b u),flipArg b (arrive n b u)) =
      if b then (u + M n,-u) else (-u,u + M n) := by
  cases b <;> simp [depart,arrive,flipArg]

end Polygon.OrbitMark.Closing.CyclicArms
