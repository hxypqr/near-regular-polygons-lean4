import Polygon.TailJets
import Polygon.OrbitFactorArcs

/-! # Taylor data from analytic germs and holomorphic tail estimates

There is no assumption on convergence of derivatives. The gap heights
and all the spectral partial sums are fixed by the variational spectrum.
The constant in the circle bound can depend on time and the marked line.
-/
noncomputable section
namespace Polygon.Tail
open Filter Topology OrbitFactor OrbitMark

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def seriesOf (f : V → ℝ) : FormalMultilinearSeries ℝ V ℝ := by
  classical
  exact if h : AnalyticAt ℝ f 0 then h.choose else 0

theorem seriesOf_spec {f : V → ℝ} (h : AnalyticAt ℝ f 0) :
    HasFPowerSeriesAt f (seriesOf f) 0 := by
  rw [seriesOf,dif_pos h]
  exact h.choose_spec

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def full (hn : 3 ≤ n) (hR : Regular n R) (t : ℝ) (x : space n) := U (body hn hR x) t

structure Estimates (hn : 3 ≤ n) (hR : Regular n R) : Prop where
  heat : ∀ t, 0 < t → AnalyticAt ℝ (full hn hR t) 0
  finite : ∀ i t, 0 < t → AnalyticAt ℝ (finiteTrace hn hR i t) 0
  circles : ∀ t, 0 < t → Circle R t (full hn hR t) (fun i => finiteTrace hn hR i t)

namespace Estimates
variable (h : Estimates hn hR)

include h in
theorem jets {t : ℝ} (ht : 0 < t) (k : ℕ) (x : space n) :
    Tendsto (fun i => seriesOf (finiteTrace hn hR i t) k (fun _ => x)) atTop
      (𝓝 (seriesOf (full hn hR t) k (fun _ => x))) :=
  (h.circles t ht).limit ht (seriesOf_spec (h.heat t ht))
    (fun i => seriesOf_spec (h.finite i t ht)) k x

def marked : MarkedSeries hn hR where
  partialSeries i t := seriesOf (finiteTrace hn hR i t)
  fullSeries t := seriesOf (full hn hR t)
  expansion i t ht := seriesOf_spec (h.finite i t ht)
  convergence _ ht k _ x := h.jets ht k x

theorem expansion : h.marked.FullExpansion := fun t ht => seriesOf_spec (h.heat t ht)

end Estimates
end Polygon.Tail
