import Polygon.CapacityDirichletCompact
import Polygon.CapacityModes

/-! A spectral input on a single physical body, stated solely as
a Hilbert basis of actual Dirichlet gradients and the weak equation
against smooth compactly supported test pairs. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter Metric
open scoped Topology RealInnerProductSpace

variable {A P K : Body}

def trials (A P : Body) : Submodule ℝ (space A) :=
  (Strict.tests P).comap (realize A).toLinearMap

lemma represent (hP : P.pts ⊆ A.pts) {z : Strict.Pair} (hz : z ∈ Strict.H0 P) :
    ∃ w : space A, realize A w = z := by
  have hw := Strict.extend hP hz
  let w : space A := ⟨z.2,z.1,hw⟩
  exact ⟨w,Prod.ext (inclusion_eq w hw) rfl⟩

theorem dense (hP : P.pts ⊆ A.pts) : (trials A P).topologicalClosure = domain A P := by
  apply le_antisymm
  · exact (trials A P).topologicalClosure_minimal
      (fun _ hz => (Strict.tests P).le_topologicalClosure hz) (domain_closed A P)
  intro v hv
  change realize A v ∈ closure (Strict.tests P : Set Strict.Pair) at hv
  change v ∈ closure (trials A P : Set (space A))
  rw [Metric.mem_closure_iff] at hv ⊢
  intro ε hε
  obtain ⟨z,hz,hz'⟩ := hv _ hε
  obtain ⟨w,rfl⟩ := represent hP ((Strict.tests P).le_topologicalClosure hz)
  refine ⟨w,hz,?_⟩
  rw [Prod.dist_eq] at hz'
  exact (max_lt_iff.mp hz').2

structure Basis (A P K : Body) where
  inside : P.pts ⊆ A.pts
  b : HilbertBasis ℕ ℝ (domain A P)
  weak : ∀ j, ∀ z ∈ Strict.tests P,
    ⟪((b j).val).val,z.2⟫ = eigen K j * ⟪inclusion A (b j).val,z.1⟫

theorem Basis.equation (B : Basis A P K) (j : ℕ) (z : domain A P) :
    ⟪B.b j,z⟫ = eigen K j * ⟪inclusion A (B.b j).val,inclusion A z.val⟫ := by
  have hc : IsClosed {p : Strict.Pair | ⟪((B.b j).val).val,p.2⟫ =
      eigen K j * ⟪inclusion A (B.b j).val,p.1⟫} := isClosed_eq (by fun_prop) (by fun_prop)
  have hz : realize A z.val ∈ closure (Strict.tests P : Set Strict.Pair) := z.property
  exact closure_minimal (fun p hp => B.weak j p hp) hc hz

def Basis.modes (B : Basis A P K) : Modes (inclusion A) (eigen K) where
  space := domain A P
  complete := domainComplete A P
  basis := B.b
  positive := eigen_pos K
  equation := B.equation

end Polygon.Capacity.Dirichlet
