import Polygon.TailFanHomeo
import Polygon.TailFanInverse
import Polygon.TailFanChain

/-! # The marked spectral perturbation theorem

The only geometric inputs are the number of vertices and the
definition of the regular reference. The moving spectral data
are the actual ordered variational eigenvalues of the marked hull.
No assumption about the heat kernel or the wave trace is made here. -/
noncomputable section
namespace Polygon.Tail
open OrbitMark OrbitFactor Physical Filter Topology
open scoped NNReal
variable {n : ℕ} [NeZero n] {R : Body}

theorem physical_pieces (hn : 3 ≤ n) (hR : Regular n R) : Pieces hn hR := by
  obtain ⟨h₀,hs⟩ := Fan.partitions hn hR
  refine ⟨h₀,?_⟩
  filter_upwards [hs,Fan.image_body hn hR,Fan.near_id hn,Fan.positive (n:=n)]
    with p hp he hf hj
  obtain ⟨f,hf,hp'⟩ := hf
  obtain ⟨T,hT,hS,ht⟩ := Fan.invert hf
  have hw (i : Fin n) (x : Plane) (hx : x ∈ cell i) : T x = Fan.forward p i x :=
    (ht x).trans (hp' i x hx)
  obtain ⟨S,hc,hg⟩ := graph _ _ T hT hS (he T hw)
  exact ⟨hp,S,hc,fun u hu i => (hg u hu).chain (hw i) (hj i)⟩

theorem marked_contours (hn : 3 ≤ n) (hR : Regular n R) :
    Contours hn hR (Fan.chart n) := (physical_pieces hn hR).contours

theorem marked_estimates (hn : 3 ≤ n) (hR : Regular n R) :
    Estimates hn hR := (physical_pieces hn hR).estimates

theorem marked_series (hn : 3 ≤ n) (hR : Regular n R) :
    ∃ S : MarkedSeries hn hR, S.FullExpansion :=
  ⟨(marked_estimates hn hR).marked,(marked_estimates hn hR).expansion⟩

end Polygon.Tail
