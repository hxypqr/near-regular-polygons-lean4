import Polygon.CornerRateFan

/-! The exact interval on each supporting line in a regular normal fan. -/

noncomputable section
namespace Polygon.CornerRate
open Set Tangential Real

def leftEnd (h : ℝ → ℝ) {n : ℕ} (i : Fin n) :=
  edgeOffset h (normal i) (normal i - turn n) (turn n)
def rightEnd (h : ℝ → ℝ) {n : ℕ} (i : Fin n) :=
  edgeOffset h (normal i) (normal i + turn n) (turn n)

variable {n : ℕ} {h : ℝ → ℝ}

lemma width_eq (h : ℝ → ℝ) (i : Fin n) :
    width h i = leftEnd h i + rightEnd h i := add_comm _ _

lemma neighbors [NeZero n] (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (i : Fin n) (x : Plane) (h₀ : face (normal i) x = h (normal i)) :
    tangent (normal i) x ∈ Icc (-leftEnd h i) (rightEnd h i) ↔
      face (normal (i+1)) x ≤ h (normal (i+1)) ∧
      face (normal (i-1)) x ≤ h (normal (i-1)) := by
  have hface : Function.Periodic (fun θ => face θ x) (2*π) := by
    intro θ
    simp [face,cos_add_two_pi,sin_add_two_pi]
  have h₁ : face (normal i + turn n) x = face (normal (i+1)) x ∧
      h (normal i + turn n) = h (normal (i+1)) := by
    rcases next_normal hn i with he|he
    · rw [he]; simp
    rw [he]
    exact ⟨hface _,hh _⟩
  have h₂ : face (normal i - turn n) x = face (normal (i-1)) x ∧
      h (normal i - turn n) = h (normal (i-1)) := by
    rcases prev_normal hn i with he|he
    · rw [he]; simp
    rw [he]
    exact ⟨hface.sub_eq _,hh.sub_eq _⟩
  rw [← h₁.1,← h₁.2,← h₂.1,← h₂.2,turn_right,turn_left,h₀,
    mem_Icc,leftEnd,rightEnd,edgeOffset,edgeOffset,neg_le,le_div_iff₀ (turn_sin hn),
    le_div_iff₀ (turn_sin hn)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem side_iff (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 ≤ width h i) (i : Fin n)
    (x : Plane) (h₀ : face (normal i) x = h (normal i)) :
    x ∈ shape n h ↔ tangent (normal i) x ∈ Icc (-leftEnd h i) (rightEnd h i) := by
  haveI : NeZero n := ⟨by omega⟩
  rw [neighbors hn hh i x h₀]
  exact ⟨fun hx => ⟨hx _,hx _⟩,fun h' => adjacent_suffice hn hh hw i x h₀ h'.1 h'.2⟩

end Polygon.CornerRate
