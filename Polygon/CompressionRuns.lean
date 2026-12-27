import Polygon.CompressionPatterns

/-! # Product bounds from reduced shear words

A path through a matrix product can use the off-diagonal of every
merged shear. A final upper shear must first be deleted since it fixes
the initial column. This yields the product bound jointly with each
of the integer multiplicities in the vertical chain.
-/

noncomputable section
namespace Polygon
namespace Compression
open Unfolding Finset

variable {n : ℕ}

def Block.weight : Block n → ℕ
  | .shear _ t => t+1
  | .middle .. => 1

def weight (l : List (Block n)) := (l.map Block.weight).prod

def Normal : List (Block n) → Prop
  | _ :: b :: l => Normal (b :: l)
  | [.shear r _] => r ≠ 0
  | _ => True

private def starts : List (Block n) → Fin 2 → Prop
  | [], i => i = 0
  | .shear r _ :: _, i => r = i
  | .middle .. :: _, _ => True

private theorem exists_start (l : List (Block n)) : ∃ i, starts l i := by
  match l with
  | [] => exact ⟨0,rfl⟩
  | .shear r _ :: _ => exact ⟨r,rfl⟩
  | .middle .. :: _ => exact ⟨0,trivial⟩

private theorem allowed (hn : 5 ≤ n) (a : Block n) (l : List (Block n))
    (hr : (a :: l).IsChain compatible) (hnorm : Normal (a :: l)) :
    Normal l ∧ ∀ i, starts (a :: l) i → ∃ j, starts l j ∧
      (a.weight : ℝ) ≤ (a.matrix i j).val := by
  have htail : Normal l := by
    cases l with
    | nil => trivial
    | cons b l => exact hnorm
  refine ⟨htail,?_⟩
  intro i hi
  cases a with
  | middle k lo hi' =>
    obtain ⟨j,hj⟩ := exists_start l
    refine ⟨j,hj,?_⟩
    simp only [Block.weight,Nat.cast_one,Block.matrix,Matrix.of_apply]
    exact at_least_one hn (by omega) (by omega)
  | shear r t =>
    change r = i at hi
    subst r
    have h : ∃ j, starts l j ∧ i ≠ j := by
      match l with
      | [] => exact ⟨0,rfl,hnorm⟩
      | .shear s _ :: _ => exact ⟨s,rfl,(List.isChain_cons_cons.mp hr).1⟩
      | .middle .. :: _ => exact ⟨1-i,trivial,by fin_cases i <;> decide⟩
    obtain ⟨j,hj,he⟩ := h
    refine ⟨j,hj,?_⟩
    simp only [Block.matrix,Matrix.of_apply,if_neg he,if_true,Block.weight,Subfield.coe_mul]
    have hc : (↑(t+1:ℕ) : ground n).val = ((t+1:ℕ):ℝ) := map_natCast (ground n).subtype _
    rw [hc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (at_least_one hn (by omega) (by omega))

private theorem nonneg (T : Contract n) (hn : 5 ≤ n) (l : List (Block n)) (i : Fin 2) :
    0 ≤ (develop l i 0).val := by
  simpa only [one_mul] using (norm_nonneg _).trans (trivial_bound T hn l i 0)

private theorem large_entry (T : Contract n) (hn : 5 ≤ n) (l : List (Block n))
    (hr : l.IsChain compatible) (hnorm : Normal l) (i : Fin 2) (hi : starts l i) :
    (weight l : ℝ) ≤ (develop l i 0).val := by
  induction l generalizing i with
  | nil =>
    change i = 0 at hi
    subst i
    simp [weight,develop]
  | cons a l ih =>
    obtain ⟨htail,h⟩ := allowed hn a l hr hnorm
    obtain ⟨j,hj,hl⟩ := h i hi
    have h' := ih hr.tail htail j hj
    change ((weight (a :: l)) : ℝ) ≤ (ground n).subtype ((a.matrix * develop l) i 0)
    rw [Matrix.mul_apply,map_sum]
    simp only [map_mul,weight,List.map_cons,List.prod_cons,Nat.cast_mul,Subfield.subtype_apply]
    exact (mul_le_mul hl h' (Nat.cast_nonneg _) (a.cell T hn i j).nonneg).trans
      (single_le_sum (fun k _ => mul_nonneg (a.cell T hn i k).nonneg (nonneg T hn l k))
        (mem_univ j))

theorem product_bound (hn : 5 ≤ n) (hne : n ≠ 6) (l : List (Block n))
    (hr : l.IsChain compatible) (hnorm : Normal l) :
    (weight l : ℝ)^2 ≤ (direction l).val := by
  obtain ⟨T⟩ := exists_contract hn hne
  obtain ⟨i,hi⟩ := exists_start l
  have h := large_entry T hn l hr hnorm i hi
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  have hp := mul_nonneg (mul_nonneg
    (zero_le_one.trans (at_least_one hn (j := 2) (by omega) (by omega)))
      (nonneg T hn l 0)) (nonneg T hn l 1)
  rw [direction,Q_val]
  fin_cases i
  · exact hs.trans ((le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (sq_nonneg _)))
  · exact hs.trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) hp))

def Chain.coefficients (w : Chain n) (j : Fin n) : ℕ :=
  if j.val ∈ w.indices then w.mult j.val else 0

theorem Chain.coeff_le (hn : 5 ≤ n) (w : Chain n) (j : Fin n) :
    (w.coefficients j : ℝ) ≤ w.scalar.val := by
  change _ ≤ (ground n).subtype w.scalar
  rw [scalar,map_sum]
  simp only [map_mul,map_natCast,Subfield.subtype_apply]
  have h (i : ℕ) (hi : i ∈ w.indices) : 1 ≤ (u n i).val :=
    at_least_one hn (w.valid i hi).1 (w.valid i hi).2
  have hp (i : ℕ) (hi : i ∈ w.indices) : 0 ≤ (w.mult i : ℝ)*(u n i).val :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (h i hi))
  by_cases hj : j.val ∈ w.indices
  · rw [coefficients,if_pos hj]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (h _ hj)).trans (single_le_sum hp hj)
  · rw [coefficients,if_neg hj,Nat.cast_zero]
    exact sum_nonneg hp

theorem Chain.counting_bound (hn : 5 ≤ n) (hne : n ≠ 6)
    (w : Chain n) (hw : Normal w.blocks) (hc : 1 ≤ w.scalar.val)
    (C m : ℕ) (hu : w.square.val ≤ (C:ℝ)^2*((2:ℝ)^m)^2) :
    weight w.blocks ≤ C*2^m ∧ ∀ j, w.coefficients j * weight w.blocks ≤ C*2^m := by
  have hb : w.scalar.val * (weight w.blocks : ℝ) ≤ (C:ℝ)*2^m := by
    apply (sq_le_sq₀ (mul_nonneg (zero_le_one.trans hc) (Nat.cast_nonneg _))
      (by positivity)).mp
    rw [mul_pow,mul_pow]
    rw [square,Subfield.coe_mul,show (w.scalar^2).val = w.scalar.val^2 from
      map_pow (ground n).subtype w.scalar 2] at hu
    exact (mul_le_mul_of_nonneg_left (product_bound hn hne _ w.reduced hw)
      (sq_nonneg _)).trans hu
  refine ⟨?_,fun j => ?_⟩
  · exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg _) hc).trans hb
  · exact_mod_cast (mul_le_mul_of_nonneg_right (w.coeff_le hn j)
      (Nat.cast_nonneg _)).trans hb

end Compression
end Polygon
