import Polygon.BridgeSideValues
import Polygon.BridgeRegion
import Polygon.Arclength
import Polygon.OrbitMarkDihedral

/-! # Boundary coordinates under rotations and the normal approach -/
noncomputable section
namespace Polygon.SideKernel
open Filter Topology Set Capacity Clusters OrbitMark

variable {n : ℕ} [NeZero n] {R : Body}

lemma side_affine (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    (Side.point hn hR i s).val = vertex n i + s • (vertex n (i+1) - vertex n i) := by
  have ht : Side.turn (Contact.normal n i) = vertex n (i+1) - vertex n i := by
    have ha := Side.left_vertex hn i
    rw [Contact.midpoint hn] at ha
    unfold Side.edge at ha
    linear_combination (norm := module) (-2 : ℝ) • ha
  dsimp only [Side.point]
  rw [ht,Side.offset_eq hs,Contact.midpoint hn]
  unfold Side.edge
  module

lemma side_shift (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    OrbitMark.shift (-i) (Side.point hn hR i s).val =
      (Side.point hn hR (Side.zeroSide hn) s).val := by
  rw [side_affine hn hR _ hs,side_affine hn hR _ hs,map_add,map_smul,map_sub,
    shift_vertex,shift_vertex,← add_assoc,neg_add_cancel]
  rfl

lemma side_reflect (hn : 3 ≤ n) (hR : Regular n R) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    OrbitMark.shift (1:Fin n) (reflection (Side.point hn hR (Side.zeroSide hn) s).val) =
      (Side.point hn hR (Side.zeroSide hn) (1-s)).val := by
  have hs' : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  rw [side_affine hn hR _ hs,side_affine hn hR _ hs',show Side.zeroSide hn = (0:Fin n) from rfl,
    zero_add,map_add,map_smul,map_sub,reflected_vertex,reflected_vertex,neg_zero,
    map_add,map_smul,map_sub,shift_vertex,shift_vertex,add_zero,add_neg_cancel]
  module

lemma side_normal (hn : 3 ≤ n) (hR : Regular n R) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Tendsto (Chord.point n s) (𝓝[>] (0:ℝ))
      (𝓝[interior R.pts] (Side.point hn hR (Side.zeroSide hn) s).val) := by
  have ht : Tendsto (Chord.point n s) (𝓝[>] (0:ℝ)) (𝓝 (Chord.point n s 0)) :=
    (show Continuous (Chord.point n s) from by unfold Chord.point; fun_prop).continuousWithinAt
  have he : Chord.point n s 0 = (Side.point hn hR (Side.zeroSide hn) s).val := by
    rw [side_affine hn hR _ ⟨hs.le,hs'.le⟩,show Side.zeroSide hn = (0:Fin n) from rfl,
      Chord.point,zero_smul,sub_zero,Chord.forward_eq hn,zero_add]
  refine tendsto_nhdsWithin_iff.mpr ⟨he ▸ ht,?_⟩
  simp only [Chord.inside hn hR]
  rw [eventually_all]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Chord.base_iff hn]
    exact self_mem_nhdsWithin
  have hx := Chord.base_below hn hs hs' i hi
  rw [Chord.foot hn] at hx
  exact ht.eventually ((Chord.below_open i).mem_nhds (by
    simpa [Chord.point] using hx))

end Polygon.SideKernel
