import Polygon.OrbitShearRecutClear

/-! # Gluing the sloping sides by physical reflection -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles
open Real OrbitMark Billiard
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {s : ℝ} {K : Body} {p q : Plane}

lemma Rim.witness (h : Rim n p q) :
    ∃ i : Fin n, Core.flip i p = q ∧ Core.flip i q = p ∧
      ∀ r : ℝ, 0 < r → r < 1 → (1-r) • p + r • q ∈ Billiard.edge 0 i := by
  obtain ⟨i,h⟩ := h
  have h₀ : Core.flip i (vertex n i) = vertex n (i+1) := by rw [Core.flip_vertex];congr 1;abel
  have h₁ : Core.flip i (vertex n (i+1)) = vertex n i := by rw [Core.flip_vertex];congr 1;abel
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨i,h₀,h₁,fun r hr hr' => ?_⟩
    refine ⟨1-r,r,by linarith,hr,by ring,?_⟩
    rw [point_zero,point_zero]
  · refine ⟨i,h₁,h₀,fun r hr hr' => ?_⟩
    refine ⟨r,1-r,hr,by linarith,by ring,?_⟩
    rw [point_zero,point_zero,add_comm]

lemma Has.neighbor_wall (hn : 5 ≤ n) (h : Has n j a F) (hs : switch s) :
    ∃ i : Fin n, ∀ r : ℝ, 0 < r → r < 1 →
      F.wall n j a s r = (F.neighbor (width n j) i).wall n j (!a) (-s) r ∧
      F.wall n j a s r ∈ Billiard.edge 0 i := by
  obtain ⟨i,hp,hq,he⟩ := (h.rim hn hs).witness
  refine ⟨i,fun r hr hr' => ?_⟩
  rw [Room.wall_endpoints,Room.wall_endpoints]
  refine ⟨?_,he r hr hr'⟩
  rw [Room.neighbor_locate,Room.neighbor_locate,sub_zero,sub_self,Bool.not_not,neg_mul,
    neg_neg,neg_mul,neg_neg,hq,hp]

theorem Has.adjacent (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Has n j a F) (hs : switch s) :
    ∃ (G : Room) (i : Fin n), Has n j (!a) G ∧
      (∀ x y, reflect 0 i (F.speed x y) = G.speed x y) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        F.wall n j a s r = G.wall n j (!a) (-s) r ∧
        F.wall n j a s r ∈ Billiard.edge 0 i ∧
        (∀ u, |u| ≤ half n j a → s*u < half n j a →
          clear (0 : space n) (F.locate 0 u) (F.wall n j a s r)) ∧
        (∀ v, |v| ≤ half n j a → -s*v < half n j a →
          clear (0 : space n) (F.wall n j a s r) (G.locate (width n j) v)) := by
  obtain ⟨i,hi⟩ := h.neighbor_wall hn hs
  have hg := h.neighbor i
  have ht : switch (-s) := by rcases hs with rfl|rfl <;> simp [switch]
  refine ⟨_,i,hg,fun x y => Room.neighbor_speed hn F _ _ _ _,?_⟩
  intro r hr hr'
  obtain ⟨he,hm⟩ := hi r hr hr'
  refine ⟨he,hm,?_,?_⟩
  · intro u hu hu' k
    exact or_iff_not_imp_right.mpr fun h₀ => (h.wall_test hn H hs hr hr'
      (le_of_not_gt h₀)).1 u hu hu'
  · intro v hv hv' k
    rw [he]
    apply or_iff_not_imp_left.mpr
    intro h₀
    have hh := (hg.wall_test hn H ht hr hr' (le_of_not_gt h₀)).2
    rw [Bool.not_not] at hh
    exact hh v hv hv'

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles

