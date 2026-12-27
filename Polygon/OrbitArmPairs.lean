import Polygon.OrbitCylinderWind
import Polygon.OrbitArmExplicit

/-! # The fixed prefix for each of the three families of periods -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

def pairList (i k : Fin n) (t : ℕ) : List (Fin n) :=
  [t • Core.step i k + i,t • Core.step i k + i + i - k]

lemma loop_snoc (i k z : Fin n) (m : ℕ) :
    Core.loop i k z (m+1) = Core.loop i k z m ++
      [z + m • Core.step i k + i,z + m • Core.step i k + i + i - k] := by
  induction m generalizing z with
  | zero => simp [Core.loop]
  | succ m ih =>
    rw [Core.loop,ih,Core.loop,List.cons_append,List.cons_append,succ_nsmul,
      show z + Core.step i k + m • Core.step i k =
        z + (m • Core.step i k + Core.step i k) by abel]

lemma paired (i k : Fin n) (m : ℕ) :
    blocks (pairList i k) m = Core.loop i k 0 m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [blocks_succ,ih,pairList,loop_snoc,zero_add]

lemma pair_large (t : ℕ) : pairList (0:Fin n) 3 t =
    [-6*(t:Fin n),-6*(t:Fin n)-3] := by
  simp only [pairList,Core.step,nsmul_eq_mul]
  congr 1
  · ring
  · congr 1
    ring

lemma pair_small (t : ℕ) : pairList (1:Fin n) 2 t =
    [1-2*(t:Fin n),-2*(t:Fin n)] := by
  simp only [pairList,Core.step,nsmul_eq_mul]
  congr 1
  · ring
  · congr 1
    ring

lemma pair_side (t : ℕ) : pairList (0:Fin n) (-1) t =
    [2*(t:Fin n),2*(t:Fin n)+1] := by
  simp only [pairList,Core.step,nsmul_eq_mul]
  congr 1
  · ring
  · congr 1
    ring

lemma loop_side (z : Fin n) (m : ℕ) :
    Core.loop 0 (-1) z m = stairs z (2*m) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Core.loop,Nat.mul_succ,stairs,stairs,ih]
    simp [Core.step,← add_assoc]

end Polygon.Transfer.Shear.Core.Arms
