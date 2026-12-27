import Polygon.OrbitShearAlignEdges
import Polygon.OrbitShearAlignFourier
import Polygon.MirrorTangent

/-! # Equivariance of the specialized side covectors, including reflections

A reflection changes the sign of the angle differential and also negates
the symbol of the angular multiplier. The two signs cancel. The alternating
component of the length differential is handled separately for even order. -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark DihedralGroup Mirror.Tangent Finset
variable {n : ℕ} [NeZero n]

lemma signs_add (he : Even n) (i j : ZMod n) : signs n (i+j) = signs n i * signs n j := by
  have e := signs_cast he (i.val + j.val)
  rwa [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_add] at e

lemma signs_neg (he : Even n) (i : ZMod n) : signs n (-i) = signs n i := by
  have e := signs_add he (-i) i
  have e' : signs n i * signs n i = 1 := by
    rw [signs,← pow_add,← two_mul]
    exact (even_two_mul i.val).neg_one_pow
  have ez : signs n 0 = 1 := by simp [signs]
  calc
    _ = signs n (-i) * (signs n i * signs n i) := by rw [e',mul_one]
    _ = _ := by rw [← mul_assoc,← e,neg_add_cancel,ez,one_mul]

lemma signs_edge (he : Even n) (g : DihedralGroup n) (i j : ZMod n) :
    signs n (edgePerm g i) * signs n (edgePerm g j) = signs n i * signs n j := by
  have e (a : ZMod n) : signs n a * signs n a = 1 := by
    calc
      _ = signs n (-a) * signs n a := by rw [signs_neg he]
      _ = 1 := by rw [← signs_add he,neg_add_cancel]; simp [signs]
  have h (a : ZMod n) : signs n (a+i) * signs n (a+j) = signs n i * signs n j := by
    rw [signs_add he,signs_add he,mul_mul_mul_comm,e,one_mul]
  cases g
  · exact h _
  · simp only [edgePerm,Equiv.trans_apply,Equiv.neg_apply,Equiv.coe_addLeft,
      signs_add he,signs_neg he]
    rw [mul_mul_mul_comm,e,one_mul]

theorem mean_frame (hn : 3 ≤ n) (g : DihedralGroup n) (x : space n) :
    (mirrorEdges hn).mean (action n g⁻¹ x) = (mirrorEdges hn).mean x := by
  simp only [Mirror.Edges.mean,LinearMap.smul_apply,LinearMap.sum_apply]
  simp_rw [fun i => (inverse_data hn g i x).1]
  rw [Equiv.sum_comp (edgePerm g) (fun i => (mirrorEdges hn).length i x)]

theorem centered_frame (hn : 3 ≤ n) (g : DihedralGroup n) (i : ZMod n) (x : space n) :
    (mirrorEdges hn).centered i (action n g⁻¹ x) = (mirrorEdges hn).centered (edgePerm g i) x := by
  simp only [Mirror.Edges.centered,LinearMap.sub_apply,mean_frame,(inverse_data hn g i x).1]

theorem alternating_frame (hn : 3 ≤ n) (g : DihedralGroup n) (i : ZMod n) (x : space n) :
    (mirrorEdges hn).alternatingPart i (action n g⁻¹ x) =
      (mirrorEdges hn).alternatingPart (edgePerm g i) x := by
  unfold Mirror.Edges.alternatingPart
  split
  next he =>
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,mul_sum,centered_frame]
    refine Fintype.sum_equiv (edgePerm g) _ _ ?_
    intro j
    have h := signs_edge he g i j
    unfold signs at h
    rw [← mul_assoc,div_mul_eq_mul_div,← h,← div_mul_eq_mul_div,mul_assoc]
  next => simp

theorem multiplier_frame (hn : 3 ≤ n) (g : DihedralGroup n) (i : ZMod n) (x : space n) :
    (mirrorEdges hn).multiplier i (action n g⁻¹ x) =
      (mirrorEdges hn).multiplier (edgePerm g i) x := by
  let η := fun j => (mirrorEdges hn).direction j x
  change Mirror.angular (fun j => (mirrorEdges hn).direction j (action n g⁻¹ x)) i =
    Mirror.angular η (edgePerm g i)
  simp_rw [fun j => (inverse_data hn g j x).2]
  cases g with
  | r a => exact Mirror.angular_displaced η a i
  | sr a =>
    simpa only [edgePerm,Equiv.trans_apply,Equiv.neg_apply,Equiv.coe_addLeft,mirrorFlag,
      if_true,sub_eq_add_neg,η] using Mirror.angular_mirrored η (-a-1) i

theorem adjusted_frame (hn : 3 ≤ n) (g : DihedralGroup n) (i : ZMod n) (x : space n) :
    (mirrorEdges hn).adjusted i (action n g⁻¹ x) = (mirrorEdges hn).adjusted (edgePerm g i) x := by
  simp only [Mirror.Edges.adjusted,LinearMap.sub_apply,LinearMap.smul_apply,
    multiplier_frame,alternating_frame]

/-- Formula (G) evaluated at a real angle on the actual marked polygon. -/
def edgeG (hn : 3 ≤ n) (j : ZMod n) (t : ℝ) (x : space n) :=
  Mirror.side (Real.pi/n) ((mirrorEdges hn).mean x)
    (fun i => (mirrorEdges hn).centered i x) (fun i => (mirrorEdges hn).adjusted i x) j t

theorem edgeG_frame (hn : 3 ≤ n) (g : DihedralGroup n) (j : ZMod n) (t : ℝ) (x : space n) :
    edgeG hn j t (action n g⁻¹ x) = edgeG hn (edgePerm g j) t x := by
  simp only [edgeG,Mirror.side,mean_frame,centered_frame,adjusted_frame]

theorem edgeG_copy (hn : 3 ≤ n) (j : Fin n) (u : ZMod n) (b : Bool) (t : ℝ) (x : space n) :
    edgeG hn ((ZMod.finEquiv n) j) t (action n (edgeCopy j u b)⁻¹ x) = edgeG hn u t x := by
  rw [edgeG_frame,edgePerm_idx,(edgeCopy_spec j u b).1]

end Polygon.Transfer.Shear.Order

