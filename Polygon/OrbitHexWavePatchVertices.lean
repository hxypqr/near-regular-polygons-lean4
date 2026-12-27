import Polygon.TailArcPerimeterHull

/-! Uniform separation of disjoint supporting sides of a moving
hexagon. The error vectors on the two sides are independent. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor Selection Set Filter Topology Metric

abbrev disjointEdges (i j : Fin 6) : Prop :=
  ∀ k : Fin 6, k = i ∨ k = i+1 → k ≠ j ∧ k ≠ j+1

lemma active_pair (A : Fin 6 → Prop)
    (ha : ∀ i j, disjointEdges i j → A i → A j → False) :
    ∃ i : Fin 6, ∀ j, A j → j = i ∨ j = i+1 := by
  by_cases hu : ∃ i, A i
  · obtain ⟨i,hi⟩ := hu
    have near : ∀ j, A j → j = i-1 ∨ j = i ∨ j = i+1 := by
      intro j hj
      by_contra h
      exact ha i j ((by decide : ∀ a b : Fin 6,
        ¬ (b = a-1 ∨ b = a ∨ b = a+1) → disjointEdges a b) i j h) hi hj
    by_cases hl : A (i-1)
    · refine ⟨i-1,fun j hj => ?_⟩
      rcases near j hj with h|h|h
      · exact Or.inl h
      · exact Or.inr (by rw [h,sub_add_cancel])
      subst j
      exact (ha (i-1) (i+1) ((by decide :
        ∀ a : Fin 6, disjointEdges (a-1) (a+1)) i) hl hj).elim
    refine ⟨i,fun j hj => (near j hj).resolve_left ?_⟩
    exact fun he => hl (he ▸ hj)
  exact ⟨0,fun j hj => (hu ⟨j,hj⟩).elim⟩

abbrev Variation := space 6 × Plane × Plane

lemma line_cont (i k : Fin 6) (f : Variation → Plane) (hf : Continuous f) :
    ContinuousAt (fun a : Variation =>
      line (displaced a.1) i (displaced a.1 k + f a)) 0 := by
  have hn : wedge (displaced (0 : space 6) i) (displaced 0 (i+1)) ≠ 0 :=
    ((oriented (show 3 ≤ 6 by decide)).self_of_nhds i).ne'
  simp only [line,LinearMap.coe_mk,AddHom.coe_mk]
  refine ContinuousAt.div ?_ ?_ ?_
  · unfold wedge displaced
    fun_prop
  · unfold wedge displaced
    fun_prop
  · exact hn

lemma vertex_shift :
    ∀ᶠ a : Variation in 𝓝 0, ∀ i j k : Fin 6, disjointEdges i j →
      line (displaced a.1) i (displaced a.1 k + a.2.1) +
        line (displaced a.1) j (displaced a.1 k + a.2.2) < 2 := by
  have hv := (oriented_hulls (show 3 ≤ 6 by decide)).self_of_nhds
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => ?_
  by_cases hd : disjointEdges i j
  · have hc := (line_cont i k (fun a => a.2.1) (by fun_prop)).add
      (line_cont j k (fun a => a.2.2) (by fun_prop))
    have h : line (displaced (0 : space 6)) i (displaced 0 k + 0) +
        line (displaced 0) j (displaced 0 k + 0) < 2 := by
      rw [add_zero]
      by_cases h : k = i ∨ k = i+1
      · obtain ⟨h₁,h₂⟩ := hd k h
        linarith [hv.bound i k,hv.off j k h₁ h₂]
      push Not at h
      linarith [hv.bound j k,hv.off i k h.1 h.2]
    exact (hc.eventually (gt_mem_nhds h)).mono fun _ ha _ => ha
  exact Eventually.of_forall fun _ h => (hd h).elim

end Polygon.Hexagon.Packet.Spectral.Charts
