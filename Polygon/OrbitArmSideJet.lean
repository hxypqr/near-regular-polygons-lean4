import Polygon.OrbitArmPeriods
import Polygon.OrbitArmPeriodJet
import Polygon.OrbitArmSideTurns

/-! # The actual moving first variation of every side arm -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

theorem side_realized (hn : 5 ≤ n) : ∃ W : Word ↥(space n), Realized false W := by
  let j := (0:Fin n)
  have V := (side_turns hn n).1
  obtain ⟨U,hu,he,hf⟩ := V.period hn (pairs_translation hn _ _)
  rw [paired,loop_side] at he
  let c := cross n 0 (by omega) false
  have ho : Outer n (axis false j) U (transverse (axis false j) (c.distance • innerAxis false j)) := by
    change Outer n _ U (transverse _ ((n * circumference n 0) • innerAxis false j))
    rw [transverse_core hn,tilt,if_neg (by decide : false ≠ true),sin_neg,circ_zero hn,
      mul_neg (2*cos (Twist.angle n)),neg_neg,
      show 2*cos (Twist.angle n)*sin (Twist.angle n) = width n 1 by
        rw [width_one,sin_two_mul];ring]
    exact hu
  have hw : (U.eval (0,0)).v = c.distance • innerAxis false j := by
    have hx := U.eval_wind (0,0)
    simp only [Int.cast_zero] at hx
    rw [hx,he]
    exact stairs_vector hn j
  refine ⟨.loops (0,-c.number) U,⟨by simp [Word.wind],?_⟩,?_,?_⟩
  · have h₀ : transverse (axis false j) (q n false • axis false j) = 0 := by
      rw [transverse,real_inner_smul_right,inner_neg_left,J_inner_self,neg_zero,mul_zero]
    have h₁ : transverse (innerAxis false j) (q n false • axis false j) = c.shift := by
      rw [transverse,real_inner_smul_right]
      refine (congrArg (q n false * ·) (turn_transverse (tilt n false) (axis_unit hn false j)).2).trans ?_
      simp [q,tilt,c,cross,Crossing.shift,width_zero]
    change Nested n (axis false j) (innerAxis false j) _
      (transverse (axis false j) _) (transverse (innerAxis false j) _)
    rw [endpoints hn,h₀,h₁]
    exact .inner c ho hw
  · intro _ b
    rw [Word.wind,outer_constant ho,he,← zpow_natCast]
    congr 1
    simp [c,cross]
  · intro a b ha hb x
    have hd := copies_develop (hf a ha b x) (2*b)
    have hz : (0:ℤ)*a + -c.number*b = ((2*b:ℕ):ℤ) := by simp [c,cross]
    rw [Word.wind,hz,zpow_natCast]
    simpa only [side_period a hb] using hd

end Polygon.Transfer.Shear.Core.Arms
