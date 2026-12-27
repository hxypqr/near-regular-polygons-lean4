import Polygon.OrbitSquareEvaluation
import Polygon.OrbitSquareNormalize
import Polygon.OrbitSquareCoord
import Polygon.OrbitLowReal

/-! # Local matrix entries of the physical square

This is the remaining perturbation statement for the square. It has
no reference to quotient coordinates on the abstract invariant ring,
to a choice of short rays, or to a proposed rank or determinant. -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Physical
open OrbitMark Square Square.Domain Filter Topology MeasureTheory Transfer

variable {R : Body} {m n : ℕ} {ι : Type} [Fintype ι]

def InvariantGerm (f : Slice → ℝ) : Prop :=
  AnalyticAt ℝ f 0 ∧ ∀ g, ∀ᶠ x in 𝓝 (0:Slice), f (action 4 g x) = f x

theorem InvariantGerm.row {f : Slice → ℝ} (h : InvariantGerm f) (A : Invariants 4 ι) :
    ∃ r, HasRow A f (f 0) r := by
  obtain ⟨F,hF,he⟩ := factor A.generates A.invariant h.1 h.2
  refine ⟨_,F,hF,?_,hF.differentiableAt.hasFDerivAt,he⟩
  simpa only [coords_zero] using he.self_of_nhds.symm

def diagonalTerm (f g : Slice → ℝ) (x : Slice) :=
  gramB x * f x + (gramU x ^ 2 - gramV x ^ 2) * g x

def crossTerm (a t : Slice → ℝ) (x : Slice) :=
  gramZ x * a x + gramU x * gramV x * t x

def variationB (hR : Regular 4 R) (m n : ℕ) :=
  ∫ p in R.pts, 2 * (dy (mode hR m n) p ^ 2 - dx (mode hR m n) p ^ 2)

def variationL (hR : Regular 4 R) (m n : ℕ) :=
  (Square.Domain.diagonal hR m n - Square.Domain.diagonal hR n m)/2

def variationD (hR : Regular 4 R) (m n : ℕ) :=
  shearTerm (mode hR m n) (mode hR n m)

/-- Analytic entries of the two-dimensional effective matrix in the
equal-parity case. Only its traceless part enters the discriminant. -/
def EvenFrame (hR : Regular 4 R) (hs : Selected m n) : Prop :=
  ∃ f g a, InvariantGerm f ∧ InvariantGerm g ∧ InvariantGerm a ∧
    f 0 = variationB hR m n ∧ g 0 = variationL hR m n ∧ a 0 = 0 ∧
    ∀ᶠ x in 𝓝 (0:Slice), splitting (by decide) hR (start hR hs) x =
      diagonalTerm f g x ^ 2 + a x ^ 2

/-- In the opposite-parity case the two off-diagonal coefficients
give the last two columns. -/
def OddFrame (hR : Regular 4 R) (hs : Selected m n) : Prop :=
  ∃ f g a t, InvariantGerm f ∧ InvariantGerm g ∧ InvariantGerm a ∧ InvariantGerm t ∧
    a 0 = variationD hR m n ∧ t 0 = coupling hR m n ∧
    ∀ᶠ x in 𝓝 (0:Slice), splitting (by decide) hR (start hR hs) x =
      diagonalTerm f g x ^ 2 + crossTerm a t x ^ 2

structure Frames (hR : Regular 4 R) : Prop where
  even : ∀ {m n : ℕ} (hs : Selected m n), Even (m+n) → EvenFrame hR hs
  odd : ∀ {m n : ℕ} (hs : Selected m n), Odd (m+n) → OddFrame hR hs

end Polygon.OrbitFactor.Quad.Physical
