import Polygon.OrbitHexWindowExactPeriods
import Polygon.OrbitHexWindowExactFlux
import Polygon.OrbitHexWaveRoutes

/-! # Verification of the physical paths of all marked hexagon arms -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark Physical Transfer Transfer.Shear.Billiard Crossing
open Transfer.Shear
variable {K : Body} {b : ℕ} {L : Leg 6}

private lemma verified (i j : Physical.Label) (w : Word)
    (h : Follow (vertex 6 i) (run w (vertex 6 j)) w) :
    Cuts 0 (point i 0) (point j 0) w := by
  rw [←pass_iff,←moved_endpoint,unfolded_eq,Physical.point_zero]
  exact h

theorem model_through (hK : Regular 6 K) (hb : 0 < b) (o : Bool) (i : Fin 3) :
    Through (Physical.legs hb o i) 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · exact verified 0 1 _ (path01 (by decide : 0 < 17))
  · exact verified 1 2 _ (path12 (by decide : 0 < 24))
  cases o
  · exact verified 2 0 _ (pathAlt hb)
  exact (verified 0 2 _ (path02 hb)).reverse (regular (by decide) hK)

theorem placed_through (hK : Regular 6 K) (hb : 0 < b) (o : Bool) (g : Physical.Group)
    (i : Fin 3) : Through (Physical.place g (Physical.legs hb o i)) 0 := by
  let L := Physical.legs hb o i
  have ht := model_through hK hb o i
  have he : Physical.face g = Transfer.Shear.edge g := by cases g <;> rfl
  change Through L 0 at ht
  rw [Through,Physical.point_zero,Physical.point_zero] at ht
  change Cuts 0 (point (perm g L.start) 0) (point (perm g L.finish) 0) (L.word.map (Physical.face g))
  rw [he,Physical.point_zero,Physical.point_zero,←ortho_vertex,←ortho_vertex]
  exact ht.relabel (by decide) g

lemma placed_segment (j : Fin 12) (o : Bool) (g : Physical.Group) (i : Fin 3) :
    (Physical.place g (Physical.legs (trials_pos j) o i)).length 0 = segment j i := by
  have he := place_length g (Physical.legs (trials_pos j) o i) 0
  rw [map_zero] at he
  rw [he]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · exact L01 (by decide : 0 < 17)
  · exact L12 (by decide : 0 < 24)
  exact L20 (trials_pos j) o

theorem placed_trajectory (hK : Regular 6 K) (j : Fin 12) (o : Bool) (g : Physical.Group)
    (i : Fin 3) : Trajectory K (Physical.place g (Physical.legs (trials_pos j) o i)) 0 := by
  exact (physical (regular (by decide) hK) _ (selected_hits (placed_segment j o g i))).mpr
    (placed_through hK (trials_pos j) o g i)

theorem family_trajectory (hK : Regular 6 K) (j : Fin 12) (k : Fin 48) (i : Fin 3) :
    Trajectory K (((family (trials_pos j)).circuits k).legs i) 0 := by
  change Trajectory K ((Physical.oriented (trials_pos j) (order48 k).1 (order48 k).2).legs i) 0
  unfold Physical.oriented
  dsimp only
  split
  · exact (selected_trajectories hK (placed_segment j _ _ (-i-1))
      (.inr (placed_trajectory hK j _ _ _))).2
  exact placed_trajectory hK j _ _ i

theorem selected_leg (hK : Regular 6 K) (j : Fin 12) (i : Fin 3)
    (h : Trajectory K L 0) (hl : L.length 0 = segment j i) :
    ∃ o g, L = Physical.place g (Physical.legs (trials_pos j) o i) := by
  obtain ⟨o,g,hs,hv⟩ := identify_launch j i (trajectory_enters hK h) hl
  have H := regular (by decide : 3 ≤ 6) hK
  exact ⟨o,g,Billiard.unique H ((test H _).mp h)
    ((test H _).mp (placed_trajectory hK j o g i)) hs hv⟩

end Polygon.Hexagon.Packet

