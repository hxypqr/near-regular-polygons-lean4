import Polygon.BridgeGroundTrace
import Polygon.BridgeGroundParam

/-! # Boundary values of finite combinations of actual modes -/

noncomputable section
namespace Polygon
namespace SideKernel
open Set Filter Topology Capacity Clusters CornerRate.Kernel

variable {n : ℕ} [NeZero n] {K : Body} {G : ℕ → Boundary K → ℝ}

theorem Traces.planar_combo (H : Traces K G) (p : Boundary K)
    (I : Finset ℕ) (c : ℕ → ℝ) (b : ℝ)
    (hp : ∀ x ∈ interior K.pts, 0 < b * pointMode K 0 x) :
    Dirichlet.PlanarValue K p.val (fun x => ∑ k ∈ I, c k * extended K k x)
      (fun x => b * extended K 0 x) (∑ k ∈ I, (c k / b) * G k p) := by
  have hz (k : ℕ) : extended K k p.val = 0 := (extension K k).zero _ p.property
  refine parametrized_value (K.compact.isClosed.frontier_subset p.property)
    (by simp [hz]) (by simp [hz]) (continuousOn_const.mul (extension K 0).continuous) ?_ ?_
  · intro x hx
    rw [(extension K 0).equal hx]
    exact hp x hx
  apply (tendsto_finsetSum I (fun k _ => (H k p).const_mul (c k / b))).congr'
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(extension K k).equal hx,(extension K 0).equal hx,div_mul_div_comm]

theorem planar_canonical (hn : 3 ≤ n) (hK : Regular n K) (p : Boundary K) (j : ℕ)
    (I : Finset ℕ) (_hI : ∀ k ∈ I, eigen K k = eigen K j) (c : ℕ → ℝ) (b : ℝ)
    (hp : ∀ x ∈ interior K.pts, 0 < b * pointMode K 0 x) :
    Dirichlet.PlanarValue K p.val (fun x => ∑ k ∈ I, c k * extended K k x)
      (fun x => b * extended K 0 x) (∑ k ∈ I, (c k / b) * canonical hn hK k p) :=
  (canonical_traces hn hK).planar_combo p I c b hp

end SideKernel
end Polygon
