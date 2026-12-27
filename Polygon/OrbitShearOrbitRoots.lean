import Polygon.OrbitShearAtlasLabel

/-! # Positive oblique coordinates for the saturated displacement atlas

The initial radial values are arbitrary nonnegative integral sums of
the short chord lengths. Only finitely many lie below a fixed bound. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Fan
open Real Finset
variable {n i : ℕ} {a b : ℝ}

def C (n i : ℕ) := Unfolding.chord (π/n) i

lemma C_reflect (hn : 5 ≤ n) (hi : i ≤ n) : C n (n-i) = C n i := by
  unfold C
  rw [← Compression.u_val hn,← Compression.u_val hn,Compression.reflect hn hi]

lemma C_zero (n : ℕ) : C n 0 = 0 := by simp [C,Unfolding.chord]
lemma C_one (hn : 5 ≤ n) : C n 1 = 1 := by
  unfold C
  rw [← Compression.u_val hn,Compression.u_one hn]
  rfl

lemma C_end (hn : 5 ≤ n) : C n n = 0 := by
  simpa [C_zero] using C_reflect hn (Nat.zero_le n)

lemma C_ge (hn : 5 ≤ n) (hi : 0 < i) (hj : i < n) : 1 ≤ C n i := by
  unfold C
  rw [← Compression.u_val hn]
  exact Compression.at_least_one hn hi hj

lemma C_nonneg (hn : 5 ≤ n) (hi : i ≤ n) : 0 ≤ C n i := by
  rcases eq_or_lt_of_le hi with rfl|hi
  · rw [C_end hn]
  by_cases h : i = 0
  · rw [h,C_zero]
  exact zero_le_one.trans (C_ge hn (by omega) hi)

lemma vertical_gap (hn : 5 ≤ n) (h : Vertical n a) : a = 0 ∨ 1 ≤ a := by
  obtain ⟨m,rfl⟩ := h
  let s := Ico 1 n
  let f := fun i => (m i:ℝ) * C n i
  have e (i) (hi : i ∈ s) : 1 ≤ C n i :=
    C_ge hn (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  by_cases hz : ∀ i ∈ s, m i = 0
  · left
    exact sum_eq_zero fun i hi => by rw [hz _ hi,Nat.cast_zero,zero_mul]
  push Not at hz
  obtain ⟨i,hi,hp⟩ := hz
  right
  apply le_trans _ (single_le_sum (f:=f) (s:=s) (fun j hj =>
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (e j hj))) hi)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp) (e i hi)

theorem finite_vertical (hn : 5 ≤ n) (B : ℕ) :
    {y : ℝ | Vertical n y ∧ y ≤ B}.Finite := by
  let decode := fun m : Fin n → Fin (B+1) =>
    ∑ i ∈ Ico 1 n, (if hi : i < n then (m ⟨i,hi⟩).val else 0 : ℕ) * C n i
  refine (Set.finite_range decode).subset ?_
  rintro y ⟨⟨m,rfl⟩,hB⟩
  have h (i) (hi : i ∈ Ico 1 n) : m i ≤ B := by
    have e (k) (hk : k ∈ Ico 1 n) : 1 ≤ C n k :=
      C_ge hn (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    have h' : (m i:ℝ) ≤ B := by
      calc
        _ ≤ m i * C n i := le_mul_of_one_le_right (Nat.cast_nonneg _) (e i hi)
        _ ≤ ∑ k ∈ Ico 1 n, (m k:ℝ) * C n k :=
          single_le_sum (f:=fun k => (m k:ℝ) * C n k)
            (fun k hk => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (e k hk))) hi
        _ ≤ _ := hB
    exact_mod_cast h'
  refine ⟨fun i => ⟨min (m i.val) B,by omega⟩,?_⟩
  apply sum_congr rfl
  intro i hi
  rw [dif_pos (mem_Ico.mp hi).2]
  simp [min_eq_left (h i hi),C]

def p (n i : ℕ) (a b : ℝ) := C n (i+1)*a + C n (i+2)*b
def q (n i : ℕ) (a b : ℝ) := C n i*a + C n (i+1)*b

/-- Positive generation by elementary sector matrices. Either boundary ray
may serve as a seed. -/
inductive Pair (n : ℕ) : ℝ → ℝ → Prop where
  | left {a : ℝ} (h : Vertical n a) : Pair n a 0
  | right {b : ℝ} (h : Vertical n b) : Pair n 0 b
  | step {a b : ℝ} (h : Pair n a b) (i : ℕ) (hi : i+2 ≤ n) :
      Pair n (p n i a b) (q n i a b)

theorem Pair.swap (hn : 5 ≤ n) (h : Pair n a b) : Pair n b a := by
  induction h with
  | left h => exact .right h
  | right h => exact .left h
  | @step a b h i hi ih =>
    have e := ih.step (n-(i+2)) (by omega)
    unfold p q at e ⊢
    rw [show n-(i+2)+1 = n-(i+1) by omega,show n-(i+2)+2 = n-i by omega,
      C_reflect hn hi,C_reflect hn (by omega : i+1 ≤ n),C_reflect hn (by omega : i ≤ n),
      add_comm (C n (i+1)*b),add_comm (C n (i+2)*b)] at e
    exact e

end Polygon.Transfer.Shear.Axis.Fan

