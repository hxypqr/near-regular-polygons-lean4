import Polygon.OrbitLowDoublet
import Polygon.TailPhysicalSpace
import Polygon.SquareModes

/-! # Isolation of the five square frequency pairs

The integer calculation distinguishes the two ordered modes from every
other positive pair. It is checked in the kernel by a finite case split. -/
noncomputable section
namespace Polygon.Square
open Real Transfer Tail.Physical
open scoped RealInnerProductSpace

def Frequency (m n : ℕ) := π^2 * energy m n

def Selected (m n : ℕ) : Prop :=
  (m = 1 ∧ n = 3) ∨ (m = 2 ∧ n = 4) ∨ (m = 1 ∧ n = 5) ∨
  (m = 1 ∧ n = 2) ∨ (m = 1 ∧ n = 4)

variable {i j m n : ℕ}

lemma Selected.positive (h : Selected m n) : 0 < m ∧ 0 < n ∧ m ≠ n := by
  unfold Selected at h
  omega

set_option maxHeartbeats 1400000 in
lemma Selected.unique (h : Selected m n) (hi : 0 < i) (hj : 0 < j)
    (he : i^2+j^2 = m^2+n^2) : (i=m ∧ j=n) ∨ (i=n ∧ j=m) := by
  have ht : m^2+n^2 ≤ 26 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have bi : i ≤ 5 := by nlinarith
  have bj : j ≤ 5 := by nlinarith
  clear ht
  interval_cases i <;> interval_cases j
  all_goals rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals revert he; decide

lemma Selected.isolated (h : Selected m n) (hi : 0 < i) (hj : 0 < j)
    (he : Frequency i j = Frequency m n) : (i=m ∧ j=n) ∨ (i=n ∧ j=m) := by
  unfold Frequency energy at he
  have hh := mul_left_cancel₀ (by positivity : π^2 ≠ 0) he
  exact h.unique hi hj (by exact_mod_cast hh)

lemma freq_swap (m n : ℕ) : Frequency n m = Frequency m n := by
  unfold Frequency energy
  rw [add_comm]

end Polygon.Square
