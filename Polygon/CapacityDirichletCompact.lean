import Polygon.CapacityDirichlet
import Polygon.CapacityCompactTrials

/-! The Dirichlet gradient space is a closed Hilbert subspace of
L²(ℝ²,ℝ²). The scalar inclusion is a compact operator. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology Metric

theorem space_closed (A : Body) : IsClosed (space A : Set Strict.Vector) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w z hw ht
  let v (i : ℕ) : space A := ⟨w i,hw i⟩
  have hc : CauchySeq v := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have ht' := cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq
    exact ht'
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete ((inclusion A).lipschitz.cauchySeq_comp hc)
  exact ⟨u,(Strict.tests A).isClosed_topologicalClosure.mem_of_tendsto
    (hu.prodMk_nhds ht) (Eventually.of_forall fun i => pair_mem (v i))⟩

instance complete (A : Body) : CompleteSpace (space A) := by
  haveI : IsClosed (space A : Set Strict.Vector) := space_closed A
  exact IsClosed.completeSpace_coe

instance domainComplete (A K : Body) : CompleteSpace (domain A K) := by
  haveI : IsClosed (domain A K : Set (space A)) := domain_closed A K
  exact IsClosed.completeSpace_coe

theorem separable (A : Body) : TopologicalSpace.SeparableSpace (space A) := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology Strict.Vector := Lp.SecondCountableTopology
  haveI : SecondCountableTopology (space A) := inferInstance
  exact inferInstance

theorem compact (A : Body) : IsCompactOperator (inclusion A) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact (inclusion A).toLinearMap
    (show (0:ℝ) < 1 from zero_lt_one)).mpr
  let M := max ‖inclusion A‖ 1
  refine ⟨_,compact_trials A (M+1),?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hv
  apply mem_trials (pair_mem v)
  · exact ((inclusion A).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg (inclusion A)) hv).trans (le_max_left ..))
  exact hv.trans (le_max_right ..)

end Polygon.Capacity.Dirichlet
