import Polygon.OrbitHexWindowExactModel

/-! # Every anchored physical three-arm circuit belongs to the 48 models

For an arbitrary candidate, adjoin it to the finite set of forward
placements and close under reversal. The trajectory test proves all
continuation conditions on this pool. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark Physical Transfer Transfer.Shear Transfer.Shear.Billiard
variable {K : Body} {j : Fin 12} {D : Circuit 6 3}

structure AnchoredPath (K : Body) (j : Fin 12) (D : Circuit 6 3) : Prop where
  length : totalLength D.legs 0 = baseLength (trials j)
  anchored : (D.legs 1).length 0 = segment j 1
  physical : ∀ i, Trajectory K (D.legs i) 0

lemma AnchoredPath.reverse (hK : Regular 6 K) (h : AnchoredPath K j D) :
    AnchoredPath K j (backwards D) := by
  refine ⟨by rw [backwards_length,h.length],?_,?_⟩
  · change (rev (D.legs 1)).length 0 = segment j 1
    rw [rev_length,h.anchored]
  obtain ⟨_,⟨f,hf,_⟩,_⟩ := legs_forced_unrestricted j D.legs h.length
  intro i
  have hl : (D.legs (-i-1)).length 0 = segment j (f.symm (-i-1)) := by
    rw [←hf,Equiv.apply_symm_apply]
  exact (selected_trajectories hK hl (.inr (h.physical _))).2

lemma anchored_placement (hK : Regular 6 K) (j : Fin 12) (o : Bool) (g : Physical.Group) :
    AnchoredPath K j (placed (trials_pos j) o g) := by
  refine ⟨?_,placed_segment j o g 1,placed_trajectory hK j o g⟩
  rw [←segment_sum,totalLength]
  exact Finset.sum_congr rfl fun i _ => placed_segment j o g i

theorem AnchoredPath.pool (hK : Regular 6 K) (h : AnchoredPath K j D) :
    ∃ U : Routes j, D ∈ U.pool := by
  classical
  let A := insert D (Finset.univ.image fun x : Bool × Physical.Group =>
    placed (trials_pos j) x.1 x.2)
  let B := A ∪ A.image backwards
  have ha (E) (he : E ∈ A) : AnchoredPath K j E := by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact h
    obtain ⟨⟨o,g⟩,_,rfl⟩ := Finset.mem_image.mp he
    exact anchored_placement hK j o g
  have hb (E) (he : E ∈ B) : AnchoredPath K j E := by
    rcases Finset.mem_union.mp he with he|he
    · exact ha E he
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp he
    exact (ha F hF).reverse hK
  refine ⟨⟨B,fun E he => (hb E he).length,fun E he => (hb E he).anchored,
    fun E he i => trajectory_enters hK ((hb E he).physical i),?_,?_,?_⟩,
    Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  · intro o g
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(o,g),Finset.mem_univ _,rfl⟩))
  · intro E he
    rcases Finset.mem_union.mp he with he|he
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp he
    rw [backwards_twice]
    exact Finset.mem_union_left _ hF
  intro E he F hf i k hu
  have H := regular (by decide : 3 ≤ 6) hK
  exact Billiard.unique H ((test H _).mp ((hb E he).physical i))
    ((test H _).mp ((hb F hf).physical k)) hu.1 hu.2

theorem AnchoredPath.exhaustive (hK : Regular 6 K) (h : AnchoredPath K j D) :
    ∃! k, (family (trials_pos j)).circuits k = D := by
  obtain ⟨U,hU⟩ := h.pool hK
  exact U.exhaustive hU

end Polygon.Hexagon.Packet

