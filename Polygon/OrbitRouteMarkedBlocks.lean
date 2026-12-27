import Polygon.OrbitSpatialAngularClipped
import Polygon.OrbitRoutePartition

/-! # Exact cyclic block factorization of an arbitrary noncommutative word

A block starts with one marked factor. It includes all subsequent
unmarked factors up to but excluding the next marked factor. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CutOrder
open scoped Fin.CommRing
variable {n r : ℕ} [NeZero n] [NeZero r] {s : Finset (Fin n)}
    (h : s.card = r) (X : Fin n → Angular.Op)

def follow (i : Fin r) : List Angular.Op :=
  List.ofFn fun j : Fin (between h i) => X (atSlot h i + (j.val:Fin n) + 1)

def block (i : Fin r) : Angular.Op := X (atSlot h i) * (follow h X i).prod

theorem follow_length (i : Fin r) : (follow h X i).length = between h i :=
  List.length_ofFn

theorem follow_mem (i : Fin r) {A : Angular.Op} (hA : A ∈ follow h X i) :
    ∃ j ∉ s, X j = A := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
  exact ⟨_,no_intermediate h i j.val j.isLt,rfl⟩

def passed (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (between h (j:Fin r) + 1)

omit [NeZero n] in
theorem passed_succ (k : ℕ) :
    passed h (k+1) = passed h k + (between h (k:Fin r) + 1) := by
  rw [passed,Finset.sum_range_succ,passed]

theorem passed_total : passed h r = n := by
  have he := partition h (fun _ => 1)
  simp only [charge,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    Finset.card_univ,Fintype.card_fin] at he
  rw [passed,←Fin.sum_univ_eq_sum_range]
  simp only [Fin.cast_val_eq_self]
  exact_mod_cast he

theorem passed_arrival (k : ℕ) :
    atSlot h 0 + (passed h k : Fin n) = atSlot h (k:Fin r) := by
  induction k with
  | zero => simp [passed]
  | succ k ih =>
    rw [passed_succ,Nat.cast_add,←add_assoc,ih,Nat.cast_add,Nat.cast_one,
      ←add_assoc,arrival,Nat.cast_succ]

def slice (X : Fin n → Angular.Op) (i : Fin n) (k : ℕ) :=
  List.ofFn (fun j : Fin k => X (i+(j.val:Fin n)))

theorem slice_add (i : Fin n) (k l : ℕ) :
    slice X i (k+l) = slice X i k ++ slice X (i+(k:Fin n)) l := by
  simp only [slice,List.ofFn_add,Fin.val_natAdd,Nat.cast_add,add_assoc]
  rfl

theorem slice_block (i : Fin r) :
    (slice X (atSlot h i) (between h i+1)).prod = block h X i := by
  simp only [slice,List.ofFn_succ,Fin.val_zero,Nat.cast_zero,add_zero,
    Fin.val_succ,Nat.cast_add,Nat.cast_one,←add_assoc,List.prod_cons,block,follow]

theorem first_blocks (k : ℕ) :
    (slice X (atSlot h 0) (passed h k)).prod =
      (List.ofFn fun i : Fin k => block h X (i.val:Fin r)).prod := by
  induction k with
  | zero => simp [slice,passed]
  | succ k ih =>
    rw [passed_succ,slice_add,List.prod_append,ih,passed_arrival,slice_block,
      List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
    rfl

theorem rotate_blocks :
    ((List.ofFn X).rotate (atSlot h 0).val).prod = (List.ofFn (block h X)).prod := by
  have he : (List.ofFn X).rotate (atSlot h 0).val = slice X (atSlot h 0) n := by
    unfold slice
    apply List.ext_getElem
    · simp
    intro k hk hk'
    rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.val_add,Nat.add_comm]
  have ht := first_blocks h X r
  rw [passed_total] at ht
  simp only [Fin.cast_val_eq_self] at ht
  exact (congrArg List.prod he).trans ht

end Polygon.Transfer.NormalForm.Sectors.CutOrder
