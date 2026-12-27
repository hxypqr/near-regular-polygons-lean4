import Polygon.OrbitShearReadFlight

/-! # The end of a strip, and continuation through an internal chord -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Remainder
open Transfer.Ray Set OrbitMark
variable {n : ℕ} [NeZero n] {K : Body} {p v w : Plane} {s : ℝ} {j k : Fin n}

lemma at_vertex (H : Arena (0 : space n) K)
    (h : Remainder n K (point j 0) (point k 0) v s) : k = j ∧ s = 0 := by
  cases h with
  | done he => exact ⟨H.injective he,rfl⟩
  | inside hi => exact ((H.vertex_frontier k).2 hi).elim
  | wall hi => exact (Set.disjoint_left.mp (H.no_vertex _) hi (H.vertex k)).elim

lemma resume (H : Arena (0 : space n) K)
    (h : Remainder n K (point j 0) p v s)
    (e : (p ∈ interior K.pts ∧ v = w) ∨
      ∃ i : Fin n, p ∈ Billiard.edge 0 i ∧ reflect 0 i v = w) :
    ∃ l : List (Fin n), Trip 0 K (point j 0) p w s l := by
  cases h with
  | done he =>
    subst p
    rcases e with ⟨hi,_⟩|⟨i,hi,_⟩
    · exact ((H.vertex_frontier j).2 hi).elim
    · exact (Set.disjoint_left.mp (H.no_vertex _) hi (H.vertex j)).elim
  | inside hi h =>
    rcases e with ⟨_,rfl⟩|⟨_,he,_⟩
    · exact ⟨_,h⟩
    · exact ((H.edge_mem he).2 hi).elim
  | @wall k _ l hi h =>
    rcases e with ⟨he,_⟩|⟨i,he,rfl⟩
    · exact ((H.edge_mem hi).2 he).elim
    have hk : k = i := H.table.unique hi he
    exact ⟨l,by rwa [← hk]⟩

end Polygon.Transfer.Shear.Billiard.Remainder

