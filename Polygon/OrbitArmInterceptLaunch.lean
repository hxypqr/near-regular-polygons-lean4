import Polygon.OrbitArmInterceptFits
import Polygon.OrbitArmTracks

/-! # The actual side and chord trajectories

The reflected words and their endpoint isometries are determined without
a winding assumption. Any word with the prescribed winding has the same
reference frames. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n a b : ℕ} [NeZero n] {K : Body}
  {V : Type} [AddCommGroup V] [Module ℝ V] {W : Word V}

lemma chord_nonempty (hn : 5 ≤ n) (a : ℕ) (hb : 0 < b) :
    Arms.chord (n:=n) a b ≠ [] := by
  have hn' : 0 < n := by omega
  have he : (1:Fin n) ∈ Arms.chord (n:=n) a b := by
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    refine ⟨0,List.mem_range.mpr (by positivity),?_⟩
    simp [smallBlock,row]
  exact List.ne_nil_of_mem he

lemma side_nonempty (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    Arms.side (n:=n) a b ≠ [] := by
  obtain ⟨T,_,H⟩ := side_track hn ha hb
  intro hh
  have hp := H.sign
  rw [hh] at hp
  norm_num [parity] at hp

lemma side_launch (hn : 5 ≤ n) (hK : Regular n K) (ha : 0 < a) (hb : 0 < b) :
    ∃ L : Leg n, L.word = Arms.side a b ∧ Billiard.Trajectory K L 0 ∧
      L.start = 0 ∧ L.finish = 1 ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {W : Word V},
        Wind false (0:Fin n) W → Fits false (0:Fin n) W a b L := by
  obtain ⟨T,ht,H⟩ := side_track hn ha hb
  obtain ⟨L,hs,hf,hw,_,tr⟩ := H.cuts.trajectory hn hK (side_nonempty hn ha hb)
    (side_end hn H ht)
  refine ⟨L,hw,tr,hs,hf,fun {V} _ _ {W} h => ⟨hs,by simpa [stop] using hf,?_⟩⟩
  rw [hw]
  rw [side_X] at H ht
  exact H.side_frames hn hb h ht

lemma chord_launch (hn : 5 ≤ n) (hK : Regular n K) (ha : 0 < a) (hb : 0 < b) :
    ∃ L : Leg n, L.word = Arms.chord a b ∧ Billiard.Trajectory K L 0 ∧
      L.start = 0 ∧ L.finish = 1+1 ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {W : Word V},
        Wind true (0:Fin n) W → Fits true (0:Fin n) W a b L := by
  obtain ⟨T,ht,H⟩ := chord_track hn ha hb
  obtain ⟨L,hs,hf,hw,_,tr⟩ := H.cuts.trajectory hn hK (chord_nonempty hn a hb)
    (chord_end hn H ht)
  refine ⟨L,hw,tr,hs,hf,fun {V} _ _ {W} h => ⟨hs,by simpa [stop] using hf,?_⟩⟩
  rw [hw]
  rw [chord_X hn] at H ht
  exact H.chord_frames hn hb h ht

theorem side_fits (hn : 5 ≤ n) (hK : Regular n K) (ha : 0 < a) (hb : 0 < b)
    (hw : Wind false (0:Fin n) W) :
    ∃ L : Leg n, L.word = Arms.side a b ∧ Billiard.Trajectory K L 0 ∧
      Fits false (0:Fin n) W a b L := by
  obtain ⟨L,hp,ht,_,_,H⟩ := side_launch hn hK ha hb
  exact ⟨L,hp,ht,H hw⟩

theorem chord_fits (hn : 5 ≤ n) (hK : Regular n K) (ha : 0 < a) (hb : 0 < b)
    (hw : Wind true (0:Fin n) W) :
    ∃ L : Leg n, L.word = Arms.chord a b ∧ Billiard.Trajectory K L 0 ∧
      Fits true (0:Fin n) W a b L := by
  obtain ⟨L,hp,ht,_,_,H⟩ := chord_launch hn hK ha hb
  exact ⟨L,hp,ht,H hw⟩

end Polygon.Transfer.Shear.Core.Arms
