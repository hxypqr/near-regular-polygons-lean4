import Polygon.OrbitShearRayArena

/-! The table of open edges and specular reflections at a mark.
The intersection of the two adjacent supporting faces is one vertex. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Tail.Fan
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}

def edge (x : space n) (i : Fin n) := openSegment ℝ (point i x) (point (i+1) x)
def reflect (x : space n) (i : Fin n) (v : Plane) :=
  (2 * inner ℝ (movedSide i x) v / ‖movedSide i x‖^2) • movedSide i x - v

namespace Arena
variable (H : Arena x K)
include H

lemma edge_mem {i : Fin n} {p : Plane} (hp : p ∈ edge x i) : p ∈ frontier K.pts :=
  H.side_mem i (openSegment_subset_segment _ _ _ hp)

lemma active {p : Plane} (h : p ∈ K.pts) {i : Fin n} (ha : face x i p = 1) :
    p = point i x ∨ p = point (i+1) x ∨ p ∈ edge x i := by
  have hb : p ∈ frontier K.pts :=
    ⟨subset_closure h,fun hi => ((H.strict _).mp hi i).ne ha⟩
  rw [H.region,H.oriented.frontier_eq] at hb
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  have hend (l : Fin n) (he : p = point l x) : p = point i x ∨ p = point (i+1) x := by
    by_cases h₁ : l = i
    · exact .inl (h₁ ▸ he)
    by_cases h₂ : l = i+1
    · exact .inr (h₂ ▸ he)
    subst p
    exact False.elim ((H.oriented.off i l h₁ h₂).ne ha)
  obtain ⟨a,b,ha₀,hb₀,he,hp⟩ := hj
  rcases ha₀.eq_or_lt with h₀|h₀
  · have h₁ : b = 1 := by linarith
    have he' : p = point (j+1) x := by rw [← hp,← h₀,h₁,zero_smul,one_smul,zero_add];rfl
    exact (hend _ he').imp_right Or.inl
  rcases hb₀.eq_or_lt with h₁|h₁
  · have h₂ : a = 1 := by linarith
    have he' : p = point j x := by rw [← hp,← h₁,h₂,zero_smul,one_smul,add_zero];rfl
    exact (hend _ he').imp_right Or.inl
  have hh : p ∈ edge x j := ⟨a,b,h₀,h₁,he,hp⟩
  by_cases hji : j = i
  · exact .inr (.inr (hji ▸ hh))
  exact False.elim ((H.hit_strict hji hh).ne ha)

lemma corner (i : Fin n) {p : Plane} (hp : p ∈ K.pts)
    (ha : face x i p = 1) (hb : face x (i-1) p = 1) : p = point i x := by
  have hi : i ≠ i-1 := by simpa using (H.successive (i-1)).1
  have hj : i+1 ≠ i-1 := by simpa using (H.successive (i-1)).2
  rcases H.active hp ha with h|h|h
  · exact h
  · rw [h] at hb
    exact False.elim ((H.oriented.off (i-1) (i+1) hj (by simpa using (H.successive i).1)).ne hb)
  · exact False.elim ((H.hit_strict hi h).ne hb)

lemma vertex (i : Fin n) : point i x ∈ K.pts.extremePoints ℝ := by
  refine ⟨H.vertex_mem i,?_⟩
  intro p hp q hq h
  have ht (j : Fin n) (hj : face x j (point i x) = 1) : face x j p = 1 := by
    obtain ⟨a,b,ha,hb,he,hab⟩ := h
    rw [← hab,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hj
    refine ((H.inside p).mp hp j).eq_or_lt.resolve_right fun hlt => ?_
    exact (add_lt_add_of_lt_of_le (mul_lt_of_lt_one_right ha hlt)
      (mul_le_of_le_one_right hb.le ((H.inside q).mp hq j))).ne (hj.trans he.symm)
  exact H.corner i hp (ht i (H.ends i).1) (ht _ (by simpa using (H.ends (i-1)).2))

lemma no_vertex (i : Fin n) : Disjoint (edge x i) (K.pts.extremePoints ℝ) := by
  refine disjoint_left.mpr fun p hp hv => ?_
  rw [H.region] at hv
  obtain ⟨j,rfl⟩ := extremePoints_convexHull_subset hv
  by_cases h : i = j
  · subst j
    have hi : i ≠ i-1 := by simpa using (H.successive (i-1)).1
    exact (H.hit_strict hi hp).ne (by simpa [displaced,point] using (H.ends (i-1)).2)
  exact (H.hit_strict h hp).ne (H.ends j).1

def table : Transfer.Ray.Table (Fin n) K where
  edge := edge x
  reflect := reflect x
  boundary _ := fun _ h => H.edge_mem h
  noVertex := H.no_vertex
  unique := fun {_ _ _} hi hj => Classical.byContradiction
    fun h => (H.hit_strict h hi).ne (H.hit_eq hj)

end Arena
end Polygon.Transfer.Shear.Billiard
