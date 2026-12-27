import Polygon.OrbitShearCoreLetters
import Polygon.OrbitShearCoreSpan

/-! The elementary core directions for the two arm types.
For either arm, the same outer core is available at each crossing. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

lemma along (hn : 5 ≤ n) (i : Fin n) (k : ℕ) :
    Carries n (turn ((k+1:ℕ)*Twist.angle n) (side i)) k := by
  have hc : circumference n k =
      2*cos (Twist.angle n) * Unfolding.chord (Twist.angle n) (k+1) := by
    rw [circumference,Unfolding.chord_succ,Twist.angle]
    ring
  refine ⟨loop (i+((k+1:ℕ):Fin n)) i 0 n,fun p => ?_⟩
  rw [full hn,span hn,hc,mul_smul (n:ℝ)]

lemma shifted (hn : 5 ≤ n) (i : Fin n) (k m : ℕ) {θ : ℝ}
    (h : (k+1:ℕ)*Twist.angle n = θ + 2*m*Twist.angle n) :
    Carries n (turn θ (side i)) k := by
  have hh := along hn (i-(m:Fin n)) k
  rw [h,← turn_comp,← side_n hn,sub_add_cancel] at hh
  exact hh

lemma left_outer (hn : 5 ≤ n) (i : Fin n) : Carries n (axis false i) 1 := by
  exact shifted hn i 1 1 (by simp [initial])

lemma left_inner (hn : 5 ≤ n) (i : Fin n) : Carries n (innerAxis false i) 0 := by
  rw [innerAxis,axis,turn_comp]
  exact shifted hn i 0 1 (by simp [initial,tilt];ring)

lemma right_outer (hn : 5 ≤ n) (i : Fin n) (m : ℕ) : Carries n (axis true i) (2*m) := by
  exact shifted hn i (2*m) m (by simp [initial];ring)

lemma right_inner (hn : 5 ≤ n) (i : Fin n) : Carries n (innerAxis true i) 0 := by
  have h := along hn (i+1) 0
  rw [side_next hn,turn_comp] at h
  rw [innerAxis,axis,turn_comp]
  rw [show tilt n true + initial n true = (0+1:ℕ)*Twist.angle n+2*Twist.angle n by
    simp [tilt,initial];ring]
  exact h

lemma right_second (hn : 5 ≤ n) (i : Fin n) : Carries n (innerAxis true i) 2 := by
  rw [innerAxis,axis,turn_comp]
  exact shifted hn i 2 0 (by simp [initial,tilt];ring)

end Polygon.Transfer.Shear.Core
