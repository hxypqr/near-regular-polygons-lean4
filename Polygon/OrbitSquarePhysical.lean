import Polygon.OrbitSquareMultiplicity
import Polygon.OrbitSquareSineMode
import Polygon.OrbitSquareDomain

/-! # The five doublets of the physical square -/
noncomputable section
namespace Polygon.Square
open Real Transfer Tail.Physical Domain
open scoped RealInnerProductSpace
variable {R : Body} {m n i : ℕ}

def physical (hR : Regular 4 R) : System R (b R) (embed R) where
  energy := Tail.Physical.weak R
  mode := mode hR
  weak := mode_weak hR
  ortho := mode_orthogonal hR
  complete := mode_complete hR

/-- Every selected level occurs exactly twice, at consecutive indices. -/
theorem square_doublet (hR : Regular 4 R) (hs : Selected m n) :
    ∃ i, eigen R i = Frequency m n ∧ Doublet R i := (physical hR).doublet hs

theorem square_resolution (hR : Regular 4 R) (hs : Selected m n)
    (hi : eigen R i = Frequency m n) :
    b R i = ⟪embed R (b R i), embed R (mode hR m n)⟫ • mode hR m n +
      ⟪embed R (b R i), embed R (mode hR n m)⟫ • mode hR n m :=
  (physical hR).resolution hs hi

def start (hR : Regular 4 R) (hs : Selected m n) := (square_doublet hR hs).choose

lemma start_eigen (hR : Regular 4 R) (hs : Selected m n) :
    eigen R (start hR hs) = Frequency m n := (square_doublet hR hs).choose_spec.1

lemma start_doublet (hR : Regular 4 R) (hs : Selected m n) :
    Doublet R (start hR hs) := (square_doublet hR hs).choose_spec.2

theorem start_spec (hR : Regular 4 R) (hs : Selected m n) (j : ℕ) :
    eigen R j = π^2 * ((m:ℝ)^2 + (n:ℝ)^2) ↔ j = start hR hs ∨ j = start hR hs + 1 := by
  have h := start_doublet hR hs j
  rw [start_eigen hR hs] at h
  exact h

end Polygon.Square
