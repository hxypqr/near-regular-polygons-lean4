import Polygon.TailPiecewise

/-! # A geometric input for the spectral argument -/
noncomputable section
namespace Polygon.Tail.Physical
open OrbitMark OrbitFactor Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {R K : Body} {p : space n}

theorem assemble_matches (hn : 3 ≤ n) (hj : ∀ i, 0 < jac p i)
    (hK : Partitions K (Fan.moved p)) (hR : Partitions R (cell (n:=n)))
    {f g : H K × H R} (hf : ∀ i, chain p i f) (hg : ∀ i, chain p i g) :
    Matches p f g := by
  have h (i : Fin n) := local_forms hn (hj i) (hf i) (hg i)
  constructor
  · rw [(hK _ _).1,energy,(hR _ _).1,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).1.symm
  · rw [(hK _ _).2,mass,(hR _ _).2,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).2.symm

def Pieces (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  Partitions R (cell (n:=n)) ∧
  ∀ᶠ p in 𝓝 (0 : space n), Partitions (body hn hR p) (Fan.moved p) ∧
    ∃ S : Submodule ℝ (H (body hn hR p) × H R),
      Covers (K:=body hn hR p) (R:=R) {x | x ∈ S} ∧ ∀ f ∈ S, ∀ i, chain p i f

variable {hn : 3 ≤ n} {hR : Regular n R}

theorem Pieces.smooth (h : Pieces hn hR) : SmoothTransport hn hR := by
  unfold SmoothTransport
  filter_upwards [h.2,Fan.positive (n:=n)] with p hp hj
  obtain ⟨hK,S,hc,hh⟩ := hp
  exact ⟨S,hc,fun f hf g hg => assemble_matches hn hj hK h.1 (hh f hf) (hh g hg)⟩

theorem Pieces.contours (h : Pieces hn hR) : Contours hn hR (Fan.chart n) :=
  h.smooth.contours

theorem Pieces.estimates (h : Pieces hn hR) : Estimates hn hR :=
  h.contours.disks.estimates

end Polygon.Tail.Physical
