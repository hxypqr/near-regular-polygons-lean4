import Polygon.OrbitSquareCorrection

noncomputable section
namespace Polygon.Square.System
open Real
open scoped RealInnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable [CompleteSpace E] (D : System R B I)



variable {m n : ℕ}
lemma y_correction (hs : Selected m n ∨ Selected n m) (L : E →L[ℝ] ℝ)
    (hl : ∀ k, L (D.sine k) = modeCoeff n m k.swap) (v : E) :
    ⟪-D.reduced m n L,v⟫ - Frequency m n * ⟪I (-D.reduced m n L), I v⟫ = -L v := by
  have hz (k : Mode) (he : level k = Frequency m n) : L (D.sine k) = 0 :=
    (hl k).trans (resonance_zero hs.symm k.swap ((level_swap k).trans (he.trans (freq_swap ..))))
  have h := D.reduced_weak m n L hz v
  rw [map_neg,inner_neg_left,inner_neg_left]
  linarith

lemma diag_add (L : E →L[ℝ] ℝ)
    (hl : ∀ k, L (D.sine k) = modeCoeff m n k) :
    directDiag m n + L (-D.reduced m n L) = Kdiag m n := by
  rw [map_neg, ← sub_eq_add_neg, D.second_diag L hl]

lemma mix_add (L G U V : E →L[ℝ] ℝ)
    (hl : ∀ k, L (D.sine k) = modeCoeff m n k)
    (hg : ∀ k, G (D.sine k) = modeCoeff m n k.swap)
    (hu : ∀ k, U (D.sine k) = modeCoeff n m k.swap)
    (hv : ∀ k, V (D.sine k) = modeCoeff n m k) :
    directMixed m n + (G (-D.reduced m n L) + V (-D.reduced m n U)) = Kmixed m n := by
  rw [map_neg,map_neg, ← neg_add, ← sub_eq_add_neg, D.second_mix L G U V hl hg hu hv]
end Polygon.Square.System
