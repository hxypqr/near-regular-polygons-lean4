import Polygon.OrbitShearArguments
import Polygon.OrbitBandLifts

/-! # The two chord offsets, including reversal and reflection -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Wave OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n : ℕ}

def offset (rev : Bool) : ℝ := if rev then -1/2 else 1/2

lemma forward_chord (h₅ : 5 ≤ n) (s f rev : Bool) (h : Shear.sign f rev = !s) (u v w : ℝ) :
    Pole.weight (beta n) (Closing.amplitude n) (arrive n s v) (xArg n true f rev w) *
    Pole.weight (beta n) (Closing.amplitude n) (yArg n true f rev w) (depart n s u) =
    Pole.weight (beta n) (Closing.amplitude n) (v+M n) (w+M n+offset rev) *
    Pole.weight (beta n) (Closing.amplitude n) (w-offset rev) u := by
  have hm := (beta_spec h₅).1
  have ht := translate_both h₅ (Closing.amplitude n)
  have hp := Pole.weight_period hm (Closing.amplitude n)
  cases s <;> cases f <;> cases rev <;> simp [Shear.sign] at h <;>
    simp only [arrive,depart,xArg,yArg,offset,Bool.false_eq_true,↓reduceIte,neg_div,
      sub_neg_eq_add,← sub_eq_add_neg]
  · rw [show w+M n+1/2 = (w-M n+1/2)+2*M n by ring,hp]
  · rw [show w+M n+1/2 = w+1/2+M n by ring,show w+M n-1/2 = w-1/2+M n by ring,ht,ht]
  · rw [show w+M n-1/2 = w-1/2+M n by ring,ht,
      show w-M n+1/2 = w+1/2-M n by ring,
      show w+1/2-M n = (w+1/2-2*M n)+M n by ring,ht,
      Pole.weight_symm _ _ (w+1/2-2*M n) u,
      Pole.weight_symm _ _ (w+1/2) u,← hp u (w+1/2-2*M n),sub_add_cancel]

lemma backward_chord (h₅ : 5 ≤ n) (s f rev : Bool) (h : Shear.sign f rev = !s) (u v w : ℝ) :
    Pole.weight (beta n) (Closing.amplitude n) (arrive n s u) (xArg n true f rev w) *
    Pole.weight (beta n) (Closing.amplitude n) (yArg n true f rev w) (depart n s v) =
    Pole.weight (beta n) (Closing.amplitude n) (v+M n) (w+M n+offset (!rev)) *
    Pole.weight (beta n) (Closing.amplitude n) (w-offset (!rev)) u := by
  have hh : Shear.sign f (!rev) = !(!s) := by
    rw [← h]
    cases f <;> cases rev <;> rfl
  rw [← forward_chord h₅ (!s) f (!rev) hh u v w,mul_comm,
    Pole.weight_symm _ _ (yArg _ _ _ _ _) _,Pole.weight_symm _ _ (arrive n s u) _]
  cases s <;> cases rev <;> rfl

end Polygon.Transfer.Shear.Order

