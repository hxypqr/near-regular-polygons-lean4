import Polygon.CapacityInterior
import Polygon.CapacityEnergyModes
import Polygon.CapacitySpaces
import Polygon.OrbitMark

/-! Construct the complete moving Hilbert model from weak eigenbases
of the physical domains. The only limiting-space input is that an
ambient H¹ function supported in the limit belongs to its H¹₀ space. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter Metric MeasureTheory OrbitMark
open scoped Topology

variable {A R : Body} {K Q P : ℕ → Body}

def Supported (A R : Body) : Prop :=
  ∀ v : space A, (∀ᵐ p ∂volume, p ∉ R.pts → inclusion A v p = 0) →
    realize A v ∈ Strict.H0 R

lemma Near.trials (h : Near K R) (A : Body) :
    ∀ v ∈ Dirichlet.trials A R, ∀ᶠ i in atTop, v ∈ domain A (K i) := by
  intro v hv
  change realize A v ∈ Strict.tests R at hv
  obtain ⟨u,hu,hs,he⟩ := hv
  filter_upwards [h.inside hu.cp hs] with i hi
  exact (Strict.tests (K i)).le_topologicalClosure (show realize A v ∈ Strict.tests (K i)
    from ⟨u,hu,hi,he⟩)

lemma Near.support (h : Near Q R) (A : Body) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ v ∈ domain A (Q i), inclusion A v ∈ supportSet R n := by
  filter_upwards [h.outside (step_pos n)] with i hi
  intro v hv
  have hz : realize A v ∈ Strict.H0 (Q i) := hv
  filter_upwards [Strict.vanish hz] with p hp
  exact fun hh => hp (fun hh' => hh (hi (interior_subset hh')))

structure Family (A R : Body) (P K : ℕ → Body) where
  container : R.pts ⊆ A.pts
  outer : ℕ → Body
  enclosing : ∀ i, (aligned (K i) R).pts ⊆ (outer i).pts
  near_outer : Near outer R
  near_inner : Approaches K R
  q : ∀ i, Basis A (outer i) (P i)
  k : ∀ i, Basis A (aligned (K i) R) (K i)
  supported : Supported A R

namespace Family
variable (F : Family A R P K)

include F in
theorem near : Near (fun i => aligned (K i) R) R := by
  unfold Near
  simp_rw [optimal_dist]
  exact F.near_inner

def spaces : Spaces Strict.Scalar (space A) (fun i => eigen (P i)) (fun i => eigen (K i)) where
  inclusion := inclusion A
  compact := compact A
  outer := fun i => (F.q i).modes
  inner := fun i => (F.k i).modes
  nested := fun i => domain_mono A (F.enclosing i)
  tests := trials A R
  exhausted := F.near.trials A
  outside := supportSet R
  closed := support_closed R
  support := F.near_outer.support A
  zero_extension := by
    intro v hv
    rw [dense F.container]
    exact F.supported v (support_limit hv)

end Family
end Polygon.Capacity.Dirichlet
