import Polygon.CapacityInterior
import Polygon.CutResponse

/-! Every point off the limiting boundary admits a single smooth
bump that carries all sufficiently late outer tests into the inner
domain. This is a direct consequence of two Hausdorff convergences. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter Metric MeasureTheory Clusters
open scoped Topology

variable {A R : Body} {K Q : ℕ → Body}

def boundaryMap (h : R.pts ⊆ A.pts) (x : Boundary R) : A.pts :=
  ⟨x.val,h (R.compact.isClosed.frontier_subset x.property)⟩

theorem boundary_embedding (h : R.pts ⊆ A.pts) : MeasurableEmbedding (boundaryMap h) := by
  haveI : CompactSpace (Boundary R) := isCompact_iff_compactSpace.mp
    (R.compact.of_isClosed_subset isClosed_frontier R.compact.isClosed.frontier_subset)
  have hc : Continuous (boundaryMap h) :=
    continuous_subtype_val.subtype_mk (fun x => h (R.compact.isClosed.frontier_subset x.property))
  have hi : Function.Injective (boundaryMap h) := fun x y he => Subtype.ext (congrArg (fun p : A.pts => p.val) he)
  exact (hc.isClosedEmbedding hi).measurableEmbedding

theorem bump (hK : Near K R) (hQ : Near Q R) {x : Plane} (hx : x ∉ frontier R.pts) :
    ∃ f : Plane → ℝ, Trials.Smooth f ∧ f x = 1 ∧
      ∀ᶠ i in atTop, tsupport f ∩ interior (Q i).pts ⊆ interior (K i).pts := by
  by_cases h : x ∈ R.pts
  · have hi : x ∈ interior R.pts := by
      by_contra hi
      exact hx ⟨subset_closure h,hi⟩
    obtain ⟨f,hf,hcp,hcd,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_interior.mem_nhds hi)
    exact ⟨f,⟨hcd,hcp⟩,he,(hK.inside hcp hf).mono fun _ hh => inter_subset_left.trans hh⟩
  obtain ⟨f,hf,hcp,hcd,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (R.compact.isClosed.isOpen_compl.mem_nhds (show x ∈ R.ptsᶜ from h))
  obtain ⟨d,hd,hs⟩ := R.compact.exists_thickening_subset_open (isClosed_tsupport f).isOpen_compl
    (fun _ hy hz => hf hz hy)
  refine ⟨f,⟨hcd,hcp⟩,he,?_⟩
  filter_upwards [hQ.outside hd] with i hi
  exact fun _ hy => (hs (hi (interior_subset hy.2)) hy.1).elim

end Polygon.Capacity.Dirichlet
