import Polygon.OrbitArmExplicit
import Polygon.OrbitShearCoreLetters

/-! # Exact moving isometry of a duplicated or shortened row -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

lemma copies_iso (x : space n) (p : List (Fin n)) (m : ℕ) :
    Path.iso x (copies p m) = (Path.iso x p)^m := by
  induction m with
  | zero => rw [copies,Path.iso,pow_zero]
  | succ m ih => rw [copies,Path.iso_append,ih,pow_succ']

def coreList (i : Fin n) (h : ℕ) := Core.loop i (i-(h:Fin n)) 0 n

lemma full_iso (x : space n) (i : Fin n) (h a : ℕ) :
    Path.iso x (row i h (4*n*a)) = (Path.iso x (coreList i h))^(2*a) := by
  rw [row_period,copies_iso]
  rfl

lemma long_iso (x : space n) (i : Fin n) (h a : ℕ) :
    Path.iso x (row i h (4*n*a+1)) =
      (Path.iso x (coreList i h))^(2*a) * Path.iso x [i] := by
  rw [row_add,Path.iso_append,full_iso]
  simp [row]

lemma short_iso (x : space n) (i : Fin n) (h : ℕ) {a : ℕ} (ha : 0 < a) :
    Path.iso x (row i h (4*n*a-1)) =
      (Path.iso x (coreList i h))^(2*a) * Path.iso x [i-(h:Fin n)] := by
  have hm : 1 ≤ 4*n*a := by have : 0 < n := NeZero.pos n;exact Nat.succ_le_of_lt (by positivity)
  have he := row_add i h (4*n*a-1) 1
  rw [Nat.sub_add_cancel hm,Nat.cast_sub hm] at he
  have hh : (i+((((4*n*a:ℕ):Fin n)-↑(1:ℕ))*(h:Fin n))) = i-(h:Fin n) := by
    simp [sub_eq_add_neg]
  rw [hh,show row (i-(h:Fin n)) h 1 = [i-(h:Fin n)] from rfl] at he
  rw [← full_iso,he,Path.iso_append,mul_assoc (Path.iso x _) (Path.iso x _) (Path.iso x _)]
  have hh := Path.iso_reverse x [i-(h:Fin n)]
  rw [List.reverse_singleton] at hh
  rw [show Path.iso x [i-(h:Fin n)] * Path.iso x [i-(h:Fin n)] = 1 from
    (congrArg (fun y => Path.iso x [i-(h:Fin n)] * y) hh).trans (mul_inv_cancel _),mul_one]

def based (p q : List (Fin n)) := p ++ q ++ p.reverse

lemma based_power (x : space n) (p q : List (Fin n)) (a : ℕ) :
    (Path.iso x (based p q))^a = Path.iso x p * Path.iso x q ^ a * (Path.iso x p)⁻¹ := by
  rw [based,Path.iso_append,Path.iso_append,Path.iso_reverse]
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ,ih,pow_succ];group

end Polygon.Transfer.Shear.Core.Arms
