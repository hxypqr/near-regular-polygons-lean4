import Polygon.OrbitShearCoreMirror

/-! Closing the lift of a two-tile cylinder by using the marking
offset, with n turns as a common (possibly nonminimal) period. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark
variable {n : ℕ} [NeZero n]

def loop (i j a : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | k+1 => (a+i) :: (a+i+i-j) :: loop i j (a+step i j) k

lemma shift_zero (x : Plane) : shift (0 : Fin n) x = x := by
  simp [shift,OrbitMark.rotation_apply,rot_apply,angle]

lemma loop_develop (hn : 5 ≤ n) (i j a : Fin n) (k : ℕ) (z : Plane) :
    develop (loop i j a k) z =
      shift a ((k : ℝ) • (normal i-normal j)) + shift (-(k • step i j)) z := by
  induction k generalizing a with
  | zero => simp [loop,develop,shift_zero]
  | succ k ih =>
    rw [loop,develop,Function.comp_apply,develop,Function.comp_apply,pair hn,
      ih,map_add (shift _),shift_add,shift_add,show -step i j+(a+step i j)=a by abel,
      show -step i j+-(k • step i j) = -((k+1) • step i j) by rw [succ_nsmul];abel,
      Nat.cast_succ,add_smul (k:ℝ) 1 (normal i-normal j),one_smul,map_add]
    abel

lemma closed (hn : 5 ≤ n) (i j a : Fin n) (k : ℕ) (hk : k • step i j = 0) (z : Plane) :
    develop (loop i j a k) z = z + shift a ((k : ℝ) • (normal i-normal j)) := by
  rw [loop_develop hn,hk,neg_zero,shift_zero,add_comm]

lemma full (hn : 5 ≤ n) (i j : Fin n) (z : Plane) :
    develop (loop i j 0 n) z = z + (n : ℝ) • (normal i-normal j) := by
  have h : n • step i j = 0 := by
    apply (ZMod.finEquiv n).injective
    rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [closed hn i j _ _ h,shift_zero]

end Polygon.Transfer.Shear.Core
