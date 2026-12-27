import Polygon.OrbitShearAlignFrame
import Polygon.OrbitEdge

/-! # Transformation of length and direction data under a change of frame -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark DihedralGroup
variable {n : ℕ} [NeZero n]

lemma rotated_pair (g : DihedralGroup n) (i : Fin n) (x : space n) :
    (side (edge g i) = ortho g (side i) ∧
      delta (edge g i) (action n g x) = ortho g (delta i x)) ∨
    (side (edge g i) = -ortho g (side i) ∧
      delta (edge g i) (action n g x) = -ortho g (delta i x)) := by
  have e (j) : (action n g x).val (perm g j) = ortho g (x.val j) := act_apply _ _ _
  rcases edge_vertices g i with ⟨h,h'⟩ | ⟨h,h'⟩
  · left
    rw [h] at h'
    simp only [side,delta_apply,h',h,e,map_sub,ortho_vertex,and_self]
  · right
    rw [h] at h'
    simp only [side,delta_apply,h',h,e,map_sub,ortho_vertex,and_self,neg_sub]

lemma rotated_data (g : DihedralGroup n) (i : Fin n) (x : space n) :
    lengthDiff (edge g i) (action n g x) = lengthDiff i x ∧
    angleDiff (edge g i) (action n g x) =
      if mirrorFlag g then -angleDiff i x else angleDiff i x := by
  have he : J (ortho g (side i)) = if mirrorFlag g then -ortho g (J (side i))
      else ortho g (J (side i)) := by
    cases g <;> simp [ortho,mirrorFlag,shift_J,reflection_J]
  rcases rotated_pair g i x with ⟨h,h'⟩|⟨h,h'⟩ <;>
    simp only [lengthDiff_apply,angleDiff_apply,h,h',map_neg,inner_neg_left,inner_neg_right,
      neg_neg,LinearIsometryEquiv.inner_map_map,he] <;>
    split <;> simp [LinearIsometryEquiv.inner_map_map]

/-- Edge-index action on residues, including the shift by one on reflections. -/
def edgePerm : DihedralGroup n → Equiv.Perm (ZMod n)
  | .r a => Equiv.addLeft a
  | .sr a => (Equiv.neg _).trans (Equiv.addLeft (-a-1))

lemma edgePerm_idx (g : DihedralGroup n) (i : Fin n) :
    edgePerm g ((ZMod.finEquiv n) i) = (ZMod.finEquiv n) (edge g i) := by
  cases g <;> simp [edgePerm,edge,mirrorFlag,perm,posIdx]
  ring

lemma inverse_data (hn : 3 ≤ n) (g : DihedralGroup n) (i : ZMod n) (x : space n) :
    (mirrorEdges hn).length i (action n g⁻¹ x) = (mirrorEdges hn).length (edgePerm g i) x ∧
    (mirrorEdges hn).direction i (action n g⁻¹ x) =
      if mirrorFlag g then -(mirrorEdges hn).direction (edgePerm g i) x
      else (mirrorEdges hn).direction (edgePerm g i) x := by
  have e : action n g (action n g⁻¹ x) = x := by
    change (action n g * action n g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have f : posIdx (edgePerm g i) = edge g (posIdx i) := by
    simpa only [posIdx,RingEquiv.apply_symm_apply,RingEquiv.symm_apply_apply]
      using congrArg (ZMod.finEquiv n).symm (edgePerm_idx g (posIdx i))
  have h := rotated_data g (posIdx i) (action n g⁻¹ x)
  rw [e,← f] at h
  change (mirrorEdges hn).length (edgePerm g i) x = (mirrorEdges hn).length i (action n g⁻¹ x) ∧
    (mirrorEdges hn).direction (edgePerm g i) x =
    (if mirrorFlag g then -(mirrorEdges hn).direction i (action n g⁻¹ x)
      else (mirrorEdges hn).direction i (action n g⁻¹ x)) at h
  rw [h.1,h.2]
  split <;> simp

end Polygon.Transfer.Shear.Order

