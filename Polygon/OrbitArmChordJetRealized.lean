import Polygon.OrbitArmChordJet
import Polygon.OrbitArmPeriods

/-! # Winding and motion of the same physical chord

The larger period precedes the smaller one. Widths add commutatively,
but the product of the two developed jets retains this order. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

theorem chord_realized (hn : 5 ≤ n) :
    ∃ W : Word ↥(space n), Realized (n:=n) true W := by
  obtain ⟨U,hu,hnU,hdU⟩ := chord_large hn
  obtain ⟨V,hv,hnV,hdV⟩ := chord_small hn
  refine ⟨.join U V,⟨by rw [Word.wind,hu,hv,one_mul],?_⟩,by simp,?_⟩
  · let e := axis true (0:Fin n)
    have h₀ : transverse e (q n true • e) = 0 := by
      rw [transverse,real_inner_smul_right,inner_neg_left,J_inner_self,neg_zero,mul_zero]
    have h₁ : transverse (innerAxis true (0:Fin n)) (q n true • e) =
        q n true * sin (tilt n true) := by
      rw [transverse,real_inner_smul_right]
      exact congrArg (q n true * ·) (turn_transverse (tilt n true) (axis_unit hn true (0:Fin n))).2
    rw [endpoints hn,h₀,h₁,q,tilt,if_pos rfl,if_pos rfl,chord_strips,add_comm (width n 0)]
    simpa only [add_zero] using Nested.join hnU hnV
  · intro a b ha _ x
    rw [Word.wind,chord_period]
    have H := (hdU a ha b x).mul (hdV a ha b x)
    convert H using 1
    funext t
    rw [Path.iso_append,Pi.mul_apply]

end Polygon.Transfer.Shear.Core.Arms
