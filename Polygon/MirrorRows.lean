import Polygon.MirrorEight

/-! Mirror-pair differences for both centers on the actual angular grids. -/
noncomputable section
namespace Polygon.Mirror
open Real

/-- A sufficient genericity condition, independent of the polygon order. -/
def Generic (u : ℝ) : Prop := ∀ k : ℤ, 8*u ≠ k

theorem countable_exceptional : Set.Countable {u | ¬Generic u} := by
  apply (Set.countable_range (fun k : ℤ => (k:ℝ)/8)).mono
  intro u hu
  change ¬ ∀ k : ℤ, 8*u ≠ k at hu
  push Not at hu
  obtain ⟨k,hk⟩ := hu
  exact ⟨k, by linarith⟩

theorem dense_generic : Dense {u | Generic u} := by
  simpa [Set.compl_setOf] using countable_exceptional.dense_compl ℝ

def angle (n : ℕ) (u : ℝ) (c j : ℤ) : ℝ := 2*π/n * (u+c+j)

lemma no_pole {n : ℕ} [NeZero n] {u : ℝ} (hu : Generic u) (c j m : ℤ) :
    sin (π/n + shift n (angle n u c j) m) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h
  apply hu (4*(k*n-1-2*c-2*j+4*m))
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold shift angle at hk
  field_simp at hk
  push_cast
  linarith

lemma octagon_generic {u : ℝ} (hu : Generic u) :
    cos (4*(π/8 + π/4*u)-π/8) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := cos_eq_zero_iff.mp h
  apply hu (8*k+1)
  apply mul_left_cancel₀ (ne_of_gt pi_pos)
  push_cast
  linarith

lemma sine_ne_zero {n : ℕ} (hn : 5 ≤ n) : sin (π/n) ≠ 0 := by
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact (sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hp)).ne'

variable {n : ℕ} [NeZero n] {u S : ℝ} {A B : ZMod n → ℝ}

/-- Specialized first variation on a single edge. -/
def side (θ S : ℝ) (A B : ZMod n → ℝ) (j : ZMod n) (τ : ℝ) : ℝ :=
  A j*cos τ + B j*sin τ + S * radius θ τ

def row (S : ℝ) (A B : ZMod n → ℝ) (c j : ℤ) (τ : ℝ) : ℝ :=
  side (π/n) S A B (c+j) τ + side (π/n) S A B (c-j) τ

/-- Annihilation of the differences from the initial point on each grid. -/
def Flat (u S : ℝ) (A B : ZMod n → ℝ) : Prop :=
  ∀ c : ℤ, c = 0 ∨ c = 1 → ∀ j m : ℤ,
    row S A B c j (shift n (angle n u c j) m) = row S A B c j (angle n u c j)

omit [NeZero n] in
private lemma row_pair (c j : ℤ) (τ : ℝ) :
    row S A B c j τ =
      pair (π/n) S (A (c+j)+A (c-j)) (B (c+j)+B (c-j)) τ := by
  unfold row side pair
  ring

lemma Flat.grid (h : Flat u S A B) (hu : Generic u) (c : ℤ) (hc : c = 0 ∨ c = 1) (j : ℤ) :
    OnGrid n (π/n) S (A (c+j)+A (c-j)) (B (c+j)+B (c-j)) (angle n u c j) := by
  refine ⟨no_pole hu c j, fun m => ?_⟩
  simpa only [row_pair] using h c hc j m

omit [NeZero n] in
private lemma standard_grid (hn : 5 ≤ n) (h₆ : n ≠ 6) (h₈ : n ≠ 8)
    {a b τ : ℝ} (h : OnGrid n (π/n) S a b τ) : a = 0 ∧ b = 0 ∧ S = 0 := by
  have hp := pair_zero (sine_ne_zero hn) (shift_injective hn h₆ h₈ τ)
    (fun i => h.1 i.val) (fun i => h.2 i.val)
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

lemma Flat.mean_zero (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    (ha : ∑ j, A j = 0) (h : Flat u S A B) : S = 0 := by
  by_cases h₈ : n = 8
  · subst n
    apply octagon_zero (A := A) (B := B) ha (sine_ne_zero hn) (octagon_generic hu)
    intro j
    have hj := h.grid hu 0 (.inl rfl) j
    rw [angle, show 2*π/(↑(8:ℕ):ℝ)*(u+↑(0:ℤ)+↑(j:ℤ)) = π/4*u+π*j/4 by
      push_cast; ring] at hj
    simpa using hj
  · exact (standard_grid hn h₆ h₈ (h.grid hu 0 (.inl rfl) 0)).2.2

/-- The two centers kill both edge sequences, including in order eight. -/
theorem mirror_zero (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    (ha : ∑ j, A j = 0) (h : Flat u S A B) :
    S = 0 ∧ (∀ j, A j = 0) ∧ ∀ j, B j = 0 := by
  have hs := h.mean_zero hn h₆ hu ha
  subst S
  have hz (c : ℤ) (hc : c = 0 ∨ c = 1) (j : ZMod n) :
      A (c+j) + A (c-j) = 0 ∧ B (c+j) + B (c-j) = 0 := by
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective j
    have hg := h.grid hu c hc j
    by_cases h₈ : n = 8
    · subst n
      exact quarter_zero hg
    · have hp := standard_grid hn h₆ h₈ hg
      exact ⟨hp.1, hp.2.1⟩
  have h₀ := hz 0 (.inl rfl)
  have h₁ := hz 1 (.inr rfl)
  simp only [Int.cast_zero, zero_add, zero_sub] at h₀
  simp only [Int.cast_one] at h₁
  exact ⟨rfl, antisymmetric (fun i => (h₀ i).1) (fun i => (h₁ i).1),
    antisymmetric (fun i => (h₀ i).2) (fun i => (h₁ i).2)⟩

end Polygon.Mirror

