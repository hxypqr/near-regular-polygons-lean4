import Polygon.OrbitEdge

/-! # First variations of the physical edge lengths and directions

For a small displacement the dot product with the old edge stays
positive. The arctangent of the ratio of the two frame coordinates
is the signed change of direction in this chart.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Module Real Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_first {f : V → Plane} {L : V →L[ℝ] Plane}
    (hf : HasFDerivAt f L 0) (hn : ‖f 0‖ ≠ 0) :
    HasFDerivAt (fun x => ‖f x‖) (‖f 0‖⁻¹ • (innerSL ℝ (f 0)).comp L) 0 := by
  have h := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext x
  simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,two_smul,
    _root_.add_apply,smul_eq_mul]
  ring

variable {n : ℕ} [NeZero n]

theorem movedSide_zero (i : Fin n) : movedSide i 0 = side i := by
  rw [movedSide_eq,map_zero,add_zero]

theorem movedSide_first (i : Fin n) : HasFDerivAt (movedSide i) (delta i) 0 := by
  rw [funext (movedSide_eq i)]
  exact (delta i).hasFDerivAt.const_add _

theorem length_first (hn : 3 ≤ n) (i : Fin n) :
    HasFDerivAt (fun x => ‖movedSide i x‖) (lengthDiff i) 0 := by
  have h := norm_first (movedSide_first i) (by rw [movedSide_zero,side_unit hn];norm_num)
  simp only [movedSide_zero,side_unit hn,inv_one,one_smul] at h
  exact h

def directionChange (i : Fin n) (x : space n) :=
  arctan (inner ℝ (J (side i)) (movedSide i x) / inner ℝ (side i) (movedSide i x))

theorem direction_domain (hn : 3 ≤ n) (i : Fin n) :
    ∀ᶠ x in 𝓝 (0 : space n), 0 < inner ℝ (side i) (movedSide i x) := by
  have ht : ContinuousAt (fun x => inner ℝ (side i) (movedSide i x)) 0 :=
    ((innerSL ℝ (side i)).continuous.comp (by
      rw [funext (movedSide_eq i)]
      exact continuous_const.add (delta i).continuous)).continuousAt
  have hp : 0 < inner ℝ (side i) (movedSide i 0) := by
    rw [movedSide_zero,real_inner_self_eq_norm_sq,side_unit hn];norm_num
  exact ht.eventually (Ioi_mem_nhds hp)

theorem direction_first (hn : 3 ≤ n) (i : Fin n) :
    HasFDerivAt (directionChange i) (angleDiff i) 0 := by
  have ha : HasFDerivAt (fun x => inner ℝ (J (side i)) (movedSide i x)) (angleDiff i) 0 :=
    (innerSL ℝ (J (side i))).hasFDerivAt.comp 0 (movedSide_first i)
  have hb : HasFDerivAt (fun x => inner ℝ (side i) (movedSide i x)) (lengthDiff i) 0 :=
    (innerSL ℝ (side i)).hasFDerivAt.comp 0 (movedSide_first i)
  have hz : inner ℝ (side i) (movedSide i 0) ≠ 0 := by
    rw [movedSide_zero,real_inner_self_eq_norm_sq,side_unit hn];norm_num
  have h := (ha.mul ((hasDerivAt_inv hz).comp_hasFDerivAt 0 hb)).arctan
  simp [movedSide_zero,J_inner_self,side_unit hn,Function.comp_def] at h
  unfold directionChange
  simp only [div_eq_mul_inv]
  exact h

private theorem fderiv_eq {f : V → ℝ} {L : V →L[ℝ] ℝ} (hf : HasFDerivAt f L 0) :
    L.toLinearMap = (fderiv ℝ f 0).toLinearMap := by rw [hf.fderiv]

set_option maxHeartbeats 800000 in
theorem mirrorEdges_physical (hn : 3 ≤ n) (j : ZMod n) :
    (mirrorEdges hn).length j =
      (fderiv ℝ (fun x => ‖movedSide (posIdx j) x‖) 0).toLinearMap ∧
    (mirrorEdges hn).direction j =
      (fderiv ℝ (directionChange (posIdx j)) 0).toLinearMap := by
  exact ⟨fderiv_eq (length_first hn (posIdx j)),fderiv_eq (direction_first hn (posIdx j))⟩

end OrbitMark
end Polygon
