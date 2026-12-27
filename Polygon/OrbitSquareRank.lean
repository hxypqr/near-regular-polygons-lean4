import Polygon.OrbitSquareCoeffUniform
import Polygon.OrbitSquareWeightedMatrix
import Polygon.OrbitSquareWeightedSpectrum
import Polygon.OrbitSquareRayQuasiSystem

/-! # The five physical splitting limits and rank at the square

Test each weak eigenvalue equation on one sine plus its first
corrector. The projected mass matrix is asymptotically orthogonal,
so a change of eigenbasis within the doublet does not affect the limit.
-/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Filter Topology Square Square.Domain Tail.Physical Transfer Low CornerRate
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {R : Body} {ι : Type} [Fintype ι]

set_option maxHeartbeats 1400000 in
theorem limits (hR : Regular 4 R) : Limits hR := by
  intro m n hs x
  let Λ := Frequency m n
  obtain ⟨C,hC,ha,hm⟩ := uniform_forms R x Λ
  obtain ⟨v,B,hb,ho,he,hμ⟩ := pair_spectrum hR hs x
  have hweak : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i (u : H R),
      pencil x Λ t u (v t i) = (levelPair hR hs x t i - Λ) *
        Physical.pulledMass (paths x t) u (v t i) := by
    filter_upwards [he] with t ht i u
    change Physical.pulledEnergy (paths x t) u (v t i) -
      Λ * Physical.pulledMass (paths x t) u (v t i) = _
    rw [ht,sub_mul]
  exact (physical hR).quasi_selected_limit (v:=v) (μ:=levelPair hR hs x)
    (w:=correct hR m n x) (K:=fullMatrix hR m n x)
    (L:=oneForm R x Λ) (Q:=twoForm R x Λ) (A:=pencil x Λ)
    (M:=fun t => Physical.pulledMass (paths x t)) hs hC ha hm hb ho hweak hμ
    (correct_weak hR hs x) (matrix_symm hR m n x) (entries hR hs x)

theorem square_rows (hn : 3 ≤ 4) (hR : Regular 4 R) (A : Invariants 4 ι) :
    SquareRows realLaw hn hR A (11/20) (Tail.arcBound hn hR) :=
  Limits.rows (hR:=hR) (limits hR) hn A

end Polygon.OrbitFactor.Quad.Weighted
