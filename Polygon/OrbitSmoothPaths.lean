import Polygon.OrbitSmoothTrace
import Polygon.OrbitSmoothLoss
import Polygon.OrbitTransferTests

/-! # Two estimates for the physical trace formula

The varying paths enter with their actual lengths at hZ. The residual
bound is taken before any Taylor expansion. The derivative loss is
imposed on the oscillatory spectral trace alone. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module OrbitMark OrbitFactor Tail Wave
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {ι : Type} [Fintype ι] {d k : ℕ}

/-- The common reference length and the unfolded length functions of
the finitely many paths contributing to one oscillatory band. -/
structure Paths (n k : ℕ) [NeZero n] where
  L : ℝ
  r : ℕ
  length : Fin k → space n → ℝ
  W : Fin k → ℝ
  variation : Fin k → Dual ℝ ↥(space n)
  reference : ∀ i, length i 0 = L
  regular : ∀ i (x : space n), ContDiffAt ℝ 2 (fun t : ℝ => length i (t • x)) 0
  first : ∀ i (x : space n),
    HasDerivAt (fun t : ℝ => length i (t • x)) (variation i x) 0

structure Localized (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ) (P : Paths n k) where
  cut : Cutoff
  amp : ℝ
  phase : ℝ
  stationary : ∀ x, Wave.Small (fun h =>
    cut.trace hn hR P.r d P.L amp phase h ∘ line x -
      travelling cut.band d P.W P.length P.L x h)
  loss : ∀ x, Wave.Loss (5+(P.r:ℝ)/2)
    (fun h => cut.trace hn hR P.r d P.L amp phase h ∘ line x)

namespace Localized
variable {P : Paths n k} (D : Localized hn hR d P)

theorem estimates (Z : Tail.Estimates hn hR) :
    Wave.Estimates (D.cut.trace hn hR P.r d P.L D.amp D.phase)
      P.W P.variation D.cut.band d (5+(P.r:ℝ)/2) :=
  from_derivatives _ _ _ _ P.length P.L
    (Eventually.mono self_mem_nhdsWithin fun _ hh => D.cut.smooth_trace Z _ _ _ _ _ hh)
    P.reference P.regular P.first D.stationary
    (fun x => subtract_smooth (by positivity) (D.loss x)
      (model_smooth P.W P.variation D.cut.band d x))

include D in
theorem calculation (Z : Tail.Estimates hn hR) :
    Calculation hn hR d (moment P.W P.variation d) :=
  .wave D.cut P.r k P.L D.amp D.phase P.W P.variation (D.estimates Z)

include D in
theorem derive (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) (A : Invariants n ι) :
    Closing.Derivation n A.presentationMap (S.fullRow A) d (moment P.W P.variation d) :=
  (D.calculation Z.disks.estimates).derive Z S A

end Localized
end Transfer
end Polygon
