import Polygon.OrbitSquareWeak
import Polygon.SquareVerified

/-! # Resonances and the two second-order coefficients

The zero denominator convention in the numerical series agrees with the
orthogonal complement in the energy space. The correction is tested by
continuous functionals before taking any sums. -/
noncomputable section
namespace Polygon.Square
open Real
open scoped RealInnerProductSpace

lemma level_sub (m n : ℕ) (k : Mode) :
    level k - Frequency m n = π^2 * modeGap m n k := by
  unfold level Frequency modeGap
  rw [mul_sub]

lemma level_swap (k : Mode) : level k.swap = level k := freq_swap .. 

lemma resonance_zero {m n : ℕ} (hs : Selected m n ∨ Selected n m) (k : Mode)
    (hk : level k = Frequency m n) : modeCoeff m n k = 0 := by
  have h : (k.1+1 = m ∧ k.2+1 = n) ∨ (k.1+1 = n ∧ k.2+1 = m) := by
    rcases hs with h|h
    · exact h.isolated (Nat.succ_pos _) (Nat.succ_pos _) hk
    · apply Or.symm
      exact h.isolated (Nat.succ_pos _) (Nat.succ_pos _) (hk.trans (freq_swap ..))
  unfold modeCoeff firstVariation
  rw [if_pos (by omega)]

namespace System
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable [CompleteSpace E] (D : System R B I)



variable {m n : ℕ}

lemma correction_weak (hs : Selected m n ∨ Selected n m) (L : E →L[ℝ] ℝ)
    (hl : ∀ k, L (D.sine k) = modeCoeff m n k) (v : E) :
    ⟪-D.reduced m n L,v⟫ - Frequency m n * ⟪I (-D.reduced m n L), I v⟫ = -L v := by
  have h := D.reduced_weak m n L (fun k hk => (hl k).trans (resonance_zero hs k hk)) v
  rw [map_neg,inner_neg_left,inner_neg_left]
  linarith

theorem second_diag (L : E →L[ℝ] ℝ)
    (hl : ∀ k, L (D.sine k) = modeCoeff m n k) :
    directDiag m n - L (D.reduced m n L) = Kdiag m n := by
  unfold Kdiag
  have h := (D.reduced_eval m n L L).tsum_eq
  simp_rw [hl,level_sub,← sq] at h
  exact congrArg (directDiag m n - ·) h.symm

theorem second_mix (L G U V : E →L[ℝ] ℝ)
    (hl : ∀ k, L (D.sine k) = modeCoeff m n k)
    (hg : ∀ k, G (D.sine k) = modeCoeff m n k.swap)
    (hu : ∀ k, U (D.sine k) = modeCoeff n m k.swap)
    (hv : ∀ k, V (D.sine k) = modeCoeff n m k) :
    directMixed m n - (G (D.reduced m n L) + V (D.reduced m n U)) = Kmixed m n := by
  unfold Kmixed
  have h := (D.reduced_eval m n L G).add (D.reduced_eval m n U V)
  simp_rw [hl,hg,hu,hv,level_sub,← add_div] at h
  exact congrArg (directMixed m n - ·) h.tsum_eq.symm

end System
end Polygon.Square
