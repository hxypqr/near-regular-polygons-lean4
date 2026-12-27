import Mathlib

/-! Formal witnesses for the nonzero modular ranks in Section 7.
The Python generator supplies arrays. The identities AB=I are proved
by kernel evaluation, independently of its elimination algorithm. -/
namespace Polygon.Hexagon
open Matrix
abbrev Table := List (List ℕ)
def entry (A : Table) (i j : ℕ) := (A[i]?.getD [])[j]?.getD 0
def matrix (n : ℕ) (A : Table) : Matrix (Fin n) (Fin n) (ZMod 10009) :=
  Matrix.of fun i j => (entry A i j : ZMod 10009)

def dot (A B : Table) (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => dot A B i j k + entry A i k * entry B k j

def verify (n : ℕ) (A B : Table) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    dot A B i j n % 10009 == (if i = j then 1 else 0)

lemma dot_eq (A B : Table) (i j k : ℕ) :
    (dot A B i j k : ZMod 10009) =
    ∑ r ∈ Finset.range k, (entry A i r : ZMod 10009) * entry B r j := by
  induction k with
  | zero => simp [dot]
  | succ k ih => rw [dot, Nat.cast_add, Nat.cast_mul, ih, Finset.sum_range_succ]

theorem invertible {n : ℕ} {A B : Table} (h : verify n A B = true) :
    matrix n A * matrix n B = 1 := by
  ext i j
  have hij := List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
    j.val (List.mem_range.mpr j.isLt)
  have he : dot A B i.val j.val n % 10009 = if i.val = j.val then 1 else 0 := by
    exact of_decide_eq_true (by simpa using hij)
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin n, (entry A i k : ZMod 10009) * entry B k j) = _
  rw [← Finset.sum_range (fun k => (entry A i k : ZMod 10009) * entry B k j), ← dot_eq]
  apply ZMod.val_injective 10009
  rw [ZMod.val_natCast,he]
  by_cases hij : i = j
  · simp [hij]; rfl
  · simp [hij, Fin.val_ne_of_ne hij]

theorem rank {n : ℕ} {A B : Table} (h : verify n A B = true) :
    (matrix n A).det ≠ 0 := by
  intro hz
  have hm := congrArg Matrix.det (invertible h)
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hm
  exact (by decide : (0 : ZMod 10009) ≠ 1) hm

/-- Any lift whose entries reduce to the supplied matrix has nonzero
determinant. Producing that homomorphism is a separate number-theoretic step. -/
theorem lift {R : Type*} [CommRing R] (f : R →+* ZMod 10009) {n : ℕ} {A : Table}
    {M : Matrix (Fin n) (Fin n) R} (he : M.map f = matrix n A)
    (hr : (matrix n A).det ≠ 0) : M.det ≠ 0 := by
  intro hz
  apply hr
  rw [← he]
  change (f.mapMatrix M).det = 0
  rw [← RingHom.map_det, hz, map_zero]

end Polygon.Hexagon
