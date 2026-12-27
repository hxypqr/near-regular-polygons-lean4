import Polygon.MirrorCoordinates

/-! # The even-index sum of the centered lengths on a closed strip -/
noncomputable section
namespace Polygon.Mirror.Cylinder
open Finset
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma sum_periodic (f : ℕ → ℝ) (hf : ∀ i, f (n+i) = f i) (b : ℕ) :
    ∑ k ∈ range (n*b), f k = b * ∑ k ∈ range n, f k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, add_comm (n*b), sum_range_add]
    simp_rw [hf]
    rw [ih, Nat.cast_succ]
    ring

lemma sum_zmod (f : ZMod n → ℝ) :
    ∑ i ∈ range n, f i = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => f i)]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ (fun i => ?_)
  congr 1
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

lemma sum_twice (f : ℕ → ℝ) (l : ℕ) :
    ∑ k ∈ range (2*l), f k =
      (∑ k ∈ range l, f (2*k)) + ∑ k ∈ range l, f (2*k+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

def evenTotal (f : ZMod n → ℝ) (l : ℕ) (j : ZMod n) :=
  ∑ k ∈ range l, f (j + 2*(k:ZMod n))

lemma alternating_total {f : ZMod n → ℝ} (hf : ∑ i, f i = 0) {l : ℕ} (hl : n ∣ l) :
    Alternating (evenTotal f l) := by
  intro j
  obtain ⟨b,rfl⟩ := hl
  have h : ∑ k ∈ range (2*(n*b)), f (j+k) = 0 := by
    rw [show 2*(n*b) = n*(2*b) by ring, sum_periodic (n:=n) (fun k => f (j+k)) (by simp)]
    rw [sum_zmod (fun i => f (j+i)), show (∑ i, f (j+i)) = ∑ i, f i from
      Equiv.sum_comp (Equiv.addLeft j) f, hf, mul_zero]
  rw [sum_twice (fun k => f (j+k))] at h
  push_cast at h
  rw [← add_eq_zero_iff_eq_neg, add_comm]
  unfold evenTotal
  simp only [show ∀ k : ZMod n, j+1+2*k = j+(2*k+1) by intro; ring]
  exact h

omit [NeZero n] in
lemma total_shift {f : ZMod n → ℝ} (hf : Alternating f) (k : ℕ) :
    f (k:ZMod n) = (-1:ℝ)^k * f 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, hf, ih, pow_succ]; ring


lemma total_even {f : ZMod n → ℝ} (hf : ∑ i, f i = 0) (he : Even n) (b : ℕ) :
    evenTotal f (n*b) 0 = b * ∑ i : ZMod n, (-1:ℝ)^i.val * f i := by
  have ha := alternating_total hf (dvd_mul_right n b)
  have h : ∑ k ∈ range (2*(n*b)), (-1:ℝ)^k * f k =
      ((2*b:ℕ):ℝ) * ∑ i : ZMod n, (-1:ℝ)^i.val * f i := by
    rw [show 2*(n*b) = n*(2*b) by ring,
      sum_periodic (n:=n) (fun k => (-1:ℝ)^k * f k) (by simp [pow_add, he.neg_one_pow])]
    congr 1
    rw [← sum_zmod]
    apply sum_congr rfl
    intro k hk
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hk)]
  rw [sum_twice (fun k => (-1:ℝ)^k * f k)] at h
  have ho := ha 0
  unfold evenTotal at *
  simp only [pow_succ, pow_mul, show (-1:ℝ)^2 = 1 by norm_num, one_pow, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, one_mul, zero_add, one_mul, neg_one_mul,
    sum_neg_distrib] at ho h ⊢
  simp only [add_comm (1:ZMod n)] at ho
  linear_combination h/2 + ho/2

end Polygon.Mirror.Cylinder

