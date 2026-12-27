import Polygon.CapacityProfile

/-! Equivalence between the separated Fourier–Bessel series and its
regularized polar representation. The angular index is shifted by one. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real Bessel

variable (S : Expansion) {C R r : ℝ}

def fourierTerm (R r θ : ℝ) (n : ℕ) :=
  S.coeff (n+1) * r^S.ν * (r/R)^((n:ℝ)*S.ν) *
    F (((n:ℝ)+1)*S.ν) (S.z (r/R)) * sin ((n+1:ℕ) * (S.ν*θ))

lemma first_term (R r θ : ℝ) :
    S.fourierTerm R r θ 0 = r^S.ν * sin (S.ν*θ) * (S.coeff 1 * F S.ν (S.z (r/R))) := by
  simp [fourierTerm]
  ring

lemma higher_term (R r θ : ℝ) (n : ℕ) :
    S.fourierTerm R r θ (n+1) = r^S.ν * sin (S.ν*θ) * S.mode n (r/R) (S.ν*θ) := by
  rw [fourierTerm,angular_sine,mode,power,order,Nat.cast_succ]
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  ring

theorem series (hc : ∀ j, |S.coeff j| ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) (θ : ℝ) :
    HasSum (S.fourierTerm R r θ) (S.wave R r θ) := by
  obtain ⟨hx,hx'⟩ := scaled hR hr hs
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,S.first_term,wave,value,G,mul_add,
    add_sub_cancel_left]
  simp_rw [S.higher_term]
  exact (S.mode_sum hc hx hx'.le _).hasSum.mul_left _

end Polygon.Capacity.Expansion
