import Polygon.OrbitHexWavePatchPadded

/-! Finite measurable spatial partition of the full Dirichlet mass.
No boundary regularity is assumed for the partition. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open MeasureTheory Set Filter Metric
open scoped Classical

def mask (E : Set Plane) (hE : MeasurableSet E) : FilterMask where
  f := E.indicator (fun _ => (1:ℂ))
  measurable := (measurable_const.indicator hE).aestronglyMeasurable
  bounded := ae_of_all _ fun x => by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,norm_one]
    rw [indicator_of_notMem hx,norm_zero]
    exact zero_le_one

theorem partition (K : Body) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (c : Fin n → Plane) (m : Fin n → FilterMask),
      (∀ i, c i ∈ K.pts) ∧ (∀ i, (m i).InBall (c i) r) ∧
      ∀ p ∈ interior K.pts, ∑ i, (m i).f p = 1 := by
  let U := fun y : K.pts => ball y.val r
  have hc : K.pts ⊆ ⋃ y, U y := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hr⟩
  obtain ⟨s,hs⟩ := K.compact.elim_finite_subcover U (fun _ => isOpen_ball) hc
  let e := (Fintype.equivFin (↥s)).symm
  let c := fun i => (e i).val.val
  let F := fun i => ball (c i) r
  have hF (i) : MeasurableSet (disjointed F i) := by
    rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_ball.compl)
  refine ⟨_,c,fun i => mask _ (hF i),fun i => (e i).val.property,?_,?_⟩
  · intro i
    apply ae_of_all
    intro x hx
    exact indicator_of_notMem (fun h => hx.not_ge
      (mem_ball.mp (disjointed_subset F i h)).le) (fun _ => (1:ℂ))
  intro p hp
  have ht : p ∈ ⋃ i, disjointed F i := by
    rw [iUnion_disjointed]
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (hs (interior_subset hp))
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact mem_iUnion.mpr ⟨i,by unfold F c; rw [hi];exact h⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hi (fun _ => (1:ℂ))
  · intro j _ hj
    exact indicator_of_notMem (fun h => Set.disjoint_left.mp
      (disjoint_disjointed F hj) h hi) (fun _ => (1:ℂ))
  · simp

end Polygon.Hexagon.Packet.Spectral.Charts
