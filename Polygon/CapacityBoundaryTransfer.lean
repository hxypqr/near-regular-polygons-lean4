import Polygon.CapacityDomainFamily
import Polygon.CapacityBoundaryBump
import Polygon.CapacityFactory

/-! Boundary localization for the concrete Hilbert model. The
multiplication operator is fixed in advance and works for all
sufficiently late inner and outer domains. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory OrbitMark Clusters

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} [CompactSpace A.pts]
    (F : Family A R P K) (D : Factory A)

theorem Factory.off_boundary :
    OffBoundary (C := F.spaces.data) D.calculus (boundaryMap F.container) := by
  intro x hx
  have hx' : x.val ∉ frontier R.pts := by
    intro h
    exact hx ⟨⟨x.val,h⟩,Subtype.ext rfl⟩
  obtain ⟨f,hf,he,hl⟩ := bump F.near F.near_outer hx'
  obtain ⟨t,ht,hm⟩ := D.localize hf
  refine ⟨t,by rw [ht,he]; exact one_ne_zero,?_⟩
  filter_upwards [hl] with i hi
  exact hm (F.outer i) (aligned (K i) R) (F.q i).inside hi

theorem Family.inner_domain (i : ℕ) :
    InnerDomain D.calculus (F.spaces.pair i) (aligned (K i) R) := by
  intro w hw
  exact hw

theorem Factory.preserves (t : D.calculus.smooth) (i : ℕ) :
    ∀ w ∈ (F.spaces.pair i).K, D.calculus.mult t w ∈ (F.spaces.pair i).K :=
  fun _ hw => D.stable t (K := aligned (K i) R) hw

end Polygon.Capacity.Dirichlet
