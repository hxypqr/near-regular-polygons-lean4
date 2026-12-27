import Polygon.OrbitShearCoreWidths
import Polygon.OrbitShearCoreDirections

/-! Explicit nested powers from two-tile core words, using a common
return of n turns on each core. The witness supplies signed widths
and the zero-parameter identity, as well as a literal spelling. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

lemma left (hn : 5 ≤ n) (i : Fin n) :
    Twists n (axis false i) (innerAxis false i) (-width n 0) := by
  have ho : Turns n (axis false i) (width n 1) := by
    simpa using (left_outer hn i).outer (by omega) true
  have ht : Turns n (axis false i)
      (transverse (axis false i) ((n * circumference n 0) • innerAxis false i)) := by
    rw [transverse_core hn,tilt,if_neg (by decide : false ≠ true),sin_neg,circ_zero hn,
      mul_neg (2*cos (Twist.angle n)),neg_neg,show 2*cos (Twist.angle n)*sin (Twist.angle n) = width n 1 by
        rw [width_one,sin_two_mul];ring]
    exact ho.mul n (by omega)
  simpa using (left_inner hn i).inner (by omega) false ht

lemma right_base (hn : 5 ≤ n) (i : Fin n) :
    Turns n (axis true i) (-width n 0 + -width n 2) := by
  have h₀ : Turns n (axis true i) (-width n 0) := by
    simpa using (right_outer hn i 0).outer (by omega) false
  have h₂ : Turns n (axis true i) (-width n 2) := by
    simpa using (right_outer hn i 1).outer (by omega) false
  exact h₀.add h₂

lemma right_first (hn : 5 ≤ n) (i : Fin n) :
    Twists n (axis true i) (innerAxis true i) (width n 0) := by
  have ht : Turns n (axis true i)
      (transverse (axis true i) ((n * circumference n 0) • innerAxis true i)) := by
    rw [transverse_core hn,tilt,if_pos rfl,circ_zero hn,chord_strips,neg_add]
    exact (right_base hn i).mul n (by omega)
  simpa using (right_inner hn i).inner (by omega) true ht

lemma right_larger (hn : 5 ≤ n) (i : Fin n) :
    Twists n (axis true i) (innerAxis true i) (width n 2) := by
  have h₂ : Turns n (axis true i) (-width n 2) := by
    simpa using (right_outer hn i 1).outer (by omega) false
  have hh : Turns n (axis true i) (-width n 0 + -width n 2 + -width n 2 + -width n 4) := by
    by_cases h : n = 5
    · rw [last_degenerate h,neg_zero,add_zero]
      exact (right_base hn i).add h₂
    have h₄ : Turns n (axis true i) (-width n 4) := by
      simpa using (right_outer hn i 2).outer (by omega) false
    exact ((right_base hn i).add h₂).add h₄
  have ht : Turns n (axis true i)
      (transverse (axis true i) ((n * circumference n 2) • innerAxis true i)) := by
    rw [transverse_core hn,tilt,if_pos rfl,circ_two hn,neg_add,neg_add,neg_add]
    exact hh.mul n (by omega)
  simpa using (right_second hn i).inner (by omega) true ht

theorem winding (hn : 5 ≤ n) (chord : Bool) (i : Fin n) :
    ∃ W : Word ↥(space n), Path.literal (decoder n) W ∧ Wind chord i W := by
  have hh : Twists n (axis chord i) (innerAxis chord i) (q n chord*sin (tilt n chord)) := by
    cases chord with
    | false => simpa [q,tilt,width_zero] using left hn i
    | true =>
      simp only [q,tilt,if_true,chord_strips]
      exact (right_first hn i).add (right_larger hn i)
  obtain ⟨W,hw,he,ht⟩ := hh
  refine ⟨W,hw,he,?_⟩
  have h₀ : transverse (axis chord i) (q n chord • axis chord i) = 0 := by
    rw [transverse,real_inner_smul_right,inner_neg_left,J_inner_self,neg_zero,mul_zero]
  have h₁ : transverse (innerAxis chord i) (q n chord • axis chord i) =
      q n chord * sin (tilt n chord) := by
    rw [transverse,real_inner_smul_right]
    exact congrArg (q n chord * ·) (turn_transverse (tilt n chord) (axis_unit hn chord i)).2
  rw [endpoints hn,h₀,h₁]
  exact ht

end Polygon.Transfer.Shear.Core
