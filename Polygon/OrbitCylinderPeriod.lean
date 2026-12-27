import Polygon.OrbitCylinderStairs
import Polygon.OrbitShearCoreNested

/-! # An explicit full period of the integer strip -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

lemma stairs_join (i : Fin n) (a b : ℕ) :
    stairs i (a+b) = stairs i a ++ stairs (i+(a:Fin n)) b := by
  induction a generalizing i with
  | zero => simp [stairs]
  | succ a ih =>
    rw [Nat.succ_add,stairs,stairs,ih,List.cons_append,Nat.cast_succ,
      show i+1+(a:Fin n) = i+((a:Fin n)+1) by abel]

lemma stairs_loop (i a : Fin n) (k : ℕ) :
    loop i (i-1) a k = stairs (a+i) (2*k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [loop,ih,Nat.mul_succ,stairs,stairs,step,
      show a+i+i-(i-1) = a+i+1 by abel,
      show a+(i+i-(i-1)-(i-1))+i = a+i+1+1 by abel]

lemma block_cast (k : ℕ) : ((2*(n*k):ℕ):Fin n) = 0 := by
  apply (ZMod.finEquiv n).injective
  rw [map_natCast,map_zero]
  simp

lemma stairs_power (i : Fin n) (y : space n) (k : ℕ) :
    Path.iso y (stairs i (2*(n*k))) = (Path.iso y (stairs i (2*n)))^k := by
  induction k with
  | zero => simp [stairs,Path.iso]
  | succ k ih =>
    rw [Nat.mul_succ n,mul_add,stairs_join,block_cast,add_zero,Path.iso_append,ih,pow_succ]

lemma stairs_translation (hn : 5 ≤ n) (i : Fin n) : Path.Translation (stairs i (2*n)) := by
  intro p
  have he := stairs_loop i 0 n
  rw [zero_add] at he
  rw [← he,full hn,full hn,zero_add]

lemma stairs_vector (hn : 5 ≤ n) (i : Fin n) :
    (Path.atom (stairs i (2*n))).v = (n * circumference n 0) • innerAxis false i := by
  change develop (stairs i (2*n)) 0 = _
  have he := stairs_loop i 0 n
  rw [zero_add] at he
  have hs := normal_one hn (i-1)
  rw [sub_add_cancel] at hs
  rw [← he,full hn,zero_add,hs,circ_zero hn,mul_smul (n:ℝ),innerAxis,axis,turn_comp]
  simp only [tilt,initial,if_neg (by decide : false ≠ true),add_zero]
  have ht := side_next hn (i-1)
  rw [sub_add_cancel] at ht
  rw [ht,turn_comp,show -Twist.angle n + 2*Twist.angle n = Twist.angle n by ring]

end Polygon.Transfer.Shear.Core

