import Polygon.CapacityArc
import Polygon.CapacityFourier

/-! Uniform two-sided coefficient control from the traces at the fixed
arc, after the same scaling as in the normalized sector function. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real Bessel Arc

variable (S : Expansion) {M a b δ : ℝ} {f : ℝ → ℝ}

def arcCoeff (n : ℕ) := S.coeff (n+1) * F (((n:ℝ)+1)*S.ν) S.τ

lemma arc_factor (n : ℕ) :
    2/3 ≤ F (((n:ℝ)+1)*S.ν) S.τ ∧ |F (((n:ℝ)+1)*S.ν) S.τ| ≤ 4/3 := by
  refine range_bound ?_ S.nonneg S.small
  nlinarith [S.low,Nat.cast_nonneg (α:=ℝ) n]

theorem coefficients (hm : Arc.Matches S.arcCoeff f)
    (hf : ∀ t ∈ Set.Icc 0 π, |f t| ≤ M) (n : ℕ) :
    |S.coeff (n+1)| ≤ 3*M := by
  have h := moment_bound hf n
  rw [hm.coefficient,arcCoeff,abs_mul,abs_of_pos (half_pos pi_pos),abs_mul] at h
  have h₁ := (S.arc_factor n).1.trans (le_abs_self _)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (S.coeff (n+1)))
  have h₃ := mul_le_mul_of_nonneg_right h₂ (half_pos pi_pos).le
  apply le_of_mul_le_mul_right _ pi_pos
  linarith

theorem first_coefficient (hm : Arc.Matches S.arcCoeff f)
    (hf : ∀ t ∈ Set.Icc 0 π, 0 ≤ f t)
    (ha : 0 < a) (hab : a < b) (hb : b < π) (hδ : 0 < δ)
    (hd : ∀ t ∈ Set.Icc a b, δ ≤ f t) :
    (δ * (∫ t in a..b, sin t))/π ≤ S.coeff 1 := by
  have h := moment_lower hm.1 hf ha hab hb hd
  rw [hm.coefficient,arcCoeff,zero_add] at h
  have hp := (moment_pos ha hab hb hδ).trans_le h
  have hfirst : 0 < S.coeff 1 :=
    pos_of_mul_pos_left (pos_of_mul_pos_left hp (half_pos pi_pos).le)
      (le_trans (by norm_num) (S.arc_factor 0).1)
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (S.arc_factor 0).2)
    hfirst.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (half_pos pi_pos).le
  rw [div_le_iff₀ pi_pos]
  linarith [mul_pos hfirst pi_pos]

end Polygon.Capacity.Expansion
