import Polygon.Grid

/-! Realizing the interpolation simplex by independent choices on repeated grids. -/
noncomputable section
namespace Polygon.Mirror.Copies
open Finset

variable {V G : Type*} [AddCommGroup V] [Fintype G]
    (row : G → ℤ → V) (base : G → ℤ)

/-- All changes relative to a chosen value on each grid. -/
def moves : Set V := {w | ∃ i m, w = row i m - row i (base i)}

/-- Sum over independent choices, with an extra fixed contribution. -/
def total (w : V) {r : ℕ} (choice : Fin r → G → ℤ) :=
  w + ∑ a, ∑ i, row i (choice a i)

def initial (w : V) (r : ℕ) : V := total row w (fun _ : Fin r => base)

private lemma one_move (v : V) (hv : v ∈ moves row base) :
    ∃ b : G → ℤ, ∑ i, row i (b i) = (∑ i, row i (base i)) + v := by
  classical
  obtain ⟨i,m,rfl⟩ := hv
  refine ⟨Function.update base i m, ?_⟩
  have h : ∑ j, (row j (Function.update base i m j) - row j (base j)) =
      row i m - row i (base i) := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [sum_sub_distrib] at h
  rw [← h]
  abel

/-- Assign at most one requested change to each copy. A single grid may occur
many times in the list, including with different requested values. -/
theorem realize (w : V) (r : ℕ) (l : List V) (hl : l.length ≤ r)
    (hm : ∀ v ∈ l, v ∈ moves row base) :
    ∃ choice : Fin r → G → ℤ, total row w choice = initial row base w r + l.sum := by
  induction l generalizing r with
  | nil => exact ⟨fun _ => base, by simp [initial]⟩
  | cons v l ih =>
    cases r with
    | zero => simp at hl
    | succ r =>
      obtain ⟨b,hb⟩ := one_move row base v (hm v (by simp))
      obtain ⟨choice,hc⟩ := ih r (by simpa using hl) (fun v hv => hm v (by simp [hv]))
      refine ⟨Fin.cons b choice, ?_⟩
      simp only [initial, total, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, List.sum_cons, hb]
      simp only [initial, total] at hc
      rw [show (∑ a, ∑ i, row i (choice a i)) =
        (∑ _ : Fin r, ∑ i, row i (base i)) + l.sum from add_left_cancel
          (hc.trans (add_assoc _ _ _))]
      abel

variable [Module ℝ V] {row base} {w : V} {d r : ℕ} {H : V → ℝ}

theorem simplex (hH : Grid.Degree d H) (hr : d ≤ r)
    (hw : ∀ choice : Fin r → G → ℤ, H (total row w choice) = 0) :
    ∀ z ∈ Submodule.span ℝ (moves row base), H (initial row base w r + z) = 0 := by
  apply Grid.simplex hH
  intro l hl hm
  obtain ⟨choice,hc⟩ := realize row base w r l (hl.trans hr) hm
  rw [← hc, hw]

end Polygon.Mirror.Copies

