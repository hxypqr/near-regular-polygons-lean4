import Polygon.OrbitCyclicArms

/-! # Unordered mirror pairs in the uncompressed cyclic order

Each new side touches a member of the previous pair with the same
orientation. The two inward positions are already occupied. The proof
allows the order of the two arms to change independently at each depth.
-/
noncomputable section
namespace Polygon.OrbitMark.Closing.CyclicArms

variable {ι : Type} {l N : ℕ} {P : CyclicArms ι l}
variable {x y : ℕ → ι}

def touches (P : CyclicArms ι l) (a b c : ι) : Prop :=
  P.contact a b = .same ∨ P.contact a c = .same

structure Nested (P : CyclicArms ι l) (N : ℕ) (x y : ℕ → ι) : Prop where
  center : x 0 = y 0
  distinct : ∀ k < N, x (k+1) ≠ y (k+1)
  left : ∀ k < N, P.touches (x (k+1)) (x k) (y k)
  right : ∀ k < N, P.touches (y (k+1)) (x k) (y k)
  fresh : ∀ k, k+2 ≤ N → ∀ a, a = x (k+2) ∨ a = y (k+2) → a ≠ x k ∧ a ≠ y k

def Layer (P : CyclicArms ι l) (x y : ℕ → ι) (k : ℕ) : Prop :=
  (P.pos (x k) = P.pos (x 0) - k ∧ P.pos (y k) = P.pos (x 0) + k) ∨
  (P.pos (y k) = P.pos (x 0) - k ∧ P.pos (x k) = P.pos (x 0) + k)

namespace Nested

lemma signs (H : P.Nested N x y) (k : ℕ) (hk : k ≤ N) :
    P.sign (x k) = P.sign (x 0) ∧ P.sign (y k) = P.sign (x 0) := by
  induction k with
  | zero => simp [H.center]
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hs (a : ι) (h : P.touches a (x k) (y k)) : P.sign a = P.sign (x 0) := by
      rcases h with h|h
      · exact (P.same.mp h).2.trans h₁
      · exact (P.same.mp h).2.trans h₂
    exact ⟨hs _ (H.left k hk),hs _ (H.right k hk)⟩

lemma positions (H : P.Nested N x y) (k : ℕ) (hk : k ≤ N) : P.Layer x y k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [Layer,H.center]
    | succ k =>
      have hb := ih k (by omega) (by omega)
      let z := P.pos (x 0)
      have outside (a : ι) (ha : a = x (k+1) ∨ a = y (k+1)) (ht : P.touches a (x k) (y k)) :
          P.pos a = z - ((k+1:ℕ):ZMod l) ∨ P.pos a = z + ((k+1:ℕ):ZMod l) := by
        obtain ⟨b,he,hn⟩ : ∃ b, (P.pos b = z - k ∨ P.pos b = z + k) ∧ P.Near a b := by
          rcases hb with ⟨hx,hy⟩|⟨hy,hx⟩ <;> rcases ht with h|h
          · exact ⟨_,.inl hx,(P.same.mp h).1⟩
          · exact ⟨_,.inr hy,(P.same.mp h).1⟩
          · exact ⟨_,.inr hx,(P.same.mp h).1⟩
          · exact ⟨_,.inl hy,(P.same.mp h).1⟩
        have inward (j : ℕ) (hj : k = j+1) :
            P.pos a ≠ z - j ∧ P.pos a ≠ z + j := by
          have hh := ih j (by omega) (by omega)
          obtain ⟨h₁,h₂⟩ := H.fresh j (by omega) a (by simpa only [hj] using ha)
          have hx := P.pos.injective.ne h₁
          have hy := P.pos.injective.ne h₂
          rcases hh with ⟨h,h'⟩|⟨h',h⟩
          · exact ⟨fun e => hx (e.trans h.symm),fun e => hy (e.trans h'.symm)⟩
          · exact ⟨fun e => hy (e.trans h'.symm),fun e => hx (e.trans h.symm)⟩
        rw [Nat.cast_succ]
        rcases he with e|e <;> rcases hn with h|h <;> rw [e] at h
        · left
          rw [sub_add_eq_sub_sub,eq_sub_iff_add_eq]
          exact h
        · cases k with
          | zero => right; simpa using h.symm
          | succ j =>
            exfalso
            apply (inward j rfl).1
            rw [← h,Nat.cast_succ]
            abel
        · have he : P.pos a = z + k - 1 := eq_sub_iff_add_eq.mpr h
          cases k with
          | zero => left; simpa using he
          | succ j =>
            exfalso
            apply (inward j rfl).2
            rw [he,Nat.cast_succ]
            abel
        · right
          rw [← h,add_assoc]
      have hd := P.pos.injective.ne (H.distinct k hk)
      rcases outside _ (.inl rfl) (H.left k hk) with h|h <;>
        rcases outside _ (.inr rfl) (H.right k hk) with q|q
      · exact (hd (h.trans q.symm)).elim
      · exact Or.inl ⟨h,q⟩
      · exact Or.inr ⟨q,h⟩
      · exact (hd (h.trans q.symm)).elim

theorem sum_invariant (H : P.Nested N x y) {E : Type} [AddCommMonoid E]
    (f : ℕ → ZMod l → E) :
    ∑ k ∈ Finset.range N, (f k (P.pos (x (k+1))) + f k (P.pos (y (k+1)))) =
    ∑ k ∈ Finset.range N, (f k (P.pos (x 0) - ((k+1:ℕ):ZMod l)) +
      f k (P.pos (x 0) + ((k+1:ℕ):ZMod l))) := by
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases H.positions (k+1) (Finset.mem_range.mp hk) with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']
  · rw [h,h',add_comm]

end Nested
end Polygon.OrbitMark.Closing.CyclicArms
