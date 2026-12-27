import Polygon.OrbitShearRays

/-! # Transported prongs on the double and the angle in a single tile -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real

/-- Equality of angular coordinates on the double, up to folding its
two sectors together. -/
def SameProng (w u v : ℝ) : Prop :=
  cos (π*u/w) = cos (π*v/w)

namespace SameProng
variable {w u v : ℝ}

theorem unique (hw : 0 < w) (hu : u ∈ Set.Icc (0:ℝ) w) (hv : v ∈ Set.Icc (0:ℝ) w)
    (h : SameProng w u v) : u = v := by
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) w) : arccos (cos (π*t/w)) = π*t/w :=
    arccos_cos (div_nonneg (mul_nonneg pi_pos.le ht.1) hw.le)
      ((div_le_iff₀ hw).mpr (mul_le_mul_of_nonneg_left ht.2 pi_pos.le))
  have he := congrArg arccos h
  rw [hr u hu,hr v hv] at he
  exact mul_left_cancel₀ pi_ne_zero ((div_left_inj' hw.ne').mp he)

theorem neg (h : SameProng w u v) : SameProng w u (-v) := by
  rw [SameProng,mul_neg,neg_div,cos_neg]
  exact h

theorem back (hw : 0 < w) (h : SameProng w u v) : SameProng w u (2*w-v) := by
  rw [SameProng,show π*(2*w-v)/w = 2*π - π*v/w by field_simp,cos_two_pi_sub]
  exact h

/-- A shifted side can cross its original boundary. Both signs and
the possible fold over the opposite boundary give the same distance. -/
theorem distance {n : ℕ} {φ t s : ℝ} (hn : 5 ≤ n)
    (hφ : φ ∈ Set.Icc (0:ℝ) (wedge n)) (ht : t ∈ Set.Ioo (-(π/n)) 0)
    (hs : s = 0 ∨ s = wedge n ∨ s = π/n ∨ s = wedge n - π/n)
    (h : SameProng (wedge n) φ (s+t) ∨ SameProng (wedge n) φ (s-t)) :
    |φ-s| = -t := by
  have hp : 0 < π/n := by positivity
  have hm : 2*(π/n) ≤ wedge n := by
    rw [wedge,mul_div_assoc]
    have h₅ : (π/n)*5 ≤ π := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<n)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) pi_pos.le
    linarith
  have hw : 0 < wedge n := by linarith
  have h₁ := ht.1
  have h₂ := ht.2
  have he : φ = s+t ∨ φ = s-t := by
    rcases hs with rfl|rfl|rfl|rfl <;> rcases h with h|h
    · right; rw [h.neg.unique hw hφ (by constructor <;> linarith)];ring
    · right; exact h.unique hw hφ (by constructor <;> linarith)
    · left; exact h.unique hw hφ (by constructor <;> linarith)
    · left; rw [(h.back hw).unique hw hφ (by constructor <;> linarith)];ring
    · left; exact h.unique hw hφ (by constructor <;> linarith)
    · right; exact h.unique hw hφ (by constructor <;> linarith)
    · left; exact h.unique hw hφ (by constructor <;> linarith)
    · right; exact h.unique hw hφ (by constructor <;> linarith)
  rcases he with rfl|rfl
  · rw [add_sub_cancel_left,abs_of_neg h₂]
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_neg h₂]

end SameProng
end Polygon.Transfer.Shear

