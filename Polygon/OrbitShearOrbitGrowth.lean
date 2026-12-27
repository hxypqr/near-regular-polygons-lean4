import Polygon.OrbitShearOrbitRoots

/-! # A unit gap in the growth of the positive sector matrices -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Fan
variable {n i : ℕ} {a b : ℝ}

def Gap (a : ℝ) := a = 0 ∨ 1 ≤ a
lemma Gap.nonneg (h : Gap a) : 0 ≤ a := h.elim (fun e => e.ge) (zero_le_one.trans ·)

lemma Gap.add (h : Gap a) (e : Gap b) : Gap (a+b) := by
  rcases h with rfl|ha
  · simpa using e
  exact Or.inr (le_add_of_le_of_nonneg ha e.nonneg)

lemma Gap.mul (h : Gap a) (e : Gap b) : Gap (a*b) := by
  rcases h with rfl|ha
  · exact .inl (zero_mul _)
  rcases e with rfl|hb
  · exact .inl (mul_zero _)
  exact .inr (one_le_mul_of_one_le_of_one_le ha hb)

lemma C_gap (hn : 5 ≤ n) (hi : i ≤ n) : Gap (C n i) := by
  rcases eq_or_lt_of_le hi with rfl|hi
  · exact .inl (C_end hn)
  by_cases h : i = 0
  · subst i
    exact .inl (C_zero _)
  exact .inr (C_ge hn (by omega) hi)

lemma Pair.gap (hn : 5 ≤ n) (h : Pair n a b) : Gap a ∧ Gap b := by
  induction h with
  | left h => exact ⟨vertical_gap hn h,.inl rfl⟩
  | right h => exact ⟨.inl rfl,vertical_gap hn h⟩
  | step h i hi ih =>
    have e := C_gap hn (by omega : i+1 ≤ n)
    exact ⟨(e.mul ih.1).add ((C_gap hn hi).mul ih.2),
      ((C_gap hn (by omega : i ≤ n)).mul ih.1).add (e.mul ih.2)⟩

lemma step_bound (hn : 5 ≤ n) (hi : i+2 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + C n (i+2)*b ≤ p n i a b ∧ C n i*a + b ≤ q n i a b := by
  have he := C_ge hn (by omega : 0 < i+1) (by omega)
  exact ⟨add_le_add_left (le_mul_of_one_le_left ha he) _,
    add_le_add_right (le_mul_of_one_le_left hb he) _⟩

theorem step_growth (hn : 5 ≤ n) (hi : i+2 ≤ n) (h : Pair n a b) :
    (p n i a b = a ∧ q n i a b = b) ∨ a+b+1 ≤ p n i a b + q n i a b := by
  obtain ⟨ha,hb⟩ := h.gap hn
  obtain ⟨e,f⟩ := step_bound hn hi ha.nonneg hb.nonneg
  by_cases h₁ : 0 < i ∧ a ≠ 0
  · have h' := one_le_mul_of_one_le_of_one_le (C_ge hn h₁.1 (by omega)) (ha.resolve_left h₁.2)
    have h'' := mul_nonneg (C_nonneg hn hi) hb.nonneg
    right
    linarith
  by_cases h₂ : i+2 < n ∧ b ≠ 0
  · have h' := one_le_mul_of_one_le_of_one_le (C_ge hn (by omega) h₂.1) (hb.resolve_left h₂.2)
    have h'' := mul_nonneg (C_nonneg hn (by omega : i ≤ n)) ha.nonneg
    right
    linarith
  left
  by_cases h₃ : i = 0
  · subst i
    have hb : b = 0 := by by_contra he;exact h₂ ⟨by omega,he⟩
    simp [p,q,hb,C_one hn,C_zero]
  have ha : a = 0 := by by_contra he;exact h₁ ⟨by omega,he⟩
  by_cases h₄ : i+2 = n
  · have eq : C n (i+1) = 1 := by
      rw [show i+1 = n-1 by omega,C_reflect hn (by omega),C_one hn]
    simp [p,q,h₄,ha,C_end hn,eq]
  have hb : b = 0 := by by_contra he;exact h₂ ⟨by omega,he⟩
  simp [p,q,ha,hb]

lemma vertical_zero (n : ℕ) : Vertical n 0 := ⟨fun _ => 0,by simp⟩

theorem Pair.boundary (hn : 5 ≤ n) (h : Pair n a b) (hz : b = 0) : Vertical n a := by
  induction h with
  | left h => exact h
  | right => exact vertical_zero _
  | @step a b h i hi ih =>
    obtain ⟨ha,hb⟩ := h.gap hn
    have e := (step_bound hn hi ha.nonneg hb.nonneg).2
    have f := mul_nonneg (C_nonneg hn (by omega : i ≤ n)) ha.nonneg
    have hb' : b = 0 := by linarith [hb.nonneg]
    by_cases he : i = 0
    · simp [p,hb',he,C_one hn,ih hb']
    have h' := le_mul_of_one_le_left ha.nonneg (C_ge hn (by omega : 0 < i) (by omega))
    have ha' : a = 0 := by linarith [ha.nonneg]
    simpa [p,ha',hb'] using vertical_zero n

end Polygon.Transfer.Shear.Axis.Fan

