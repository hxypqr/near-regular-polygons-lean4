import Polygon.OrbitMarkAction
import Polygon.MirrorMoment

/-! # Unit edges of the actual marked vertex slice

The edge differential splits into length and angle against the moving
orthonormal frame. Summation by parts changes the angular sum into the
rotational constraint on the vertices.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Module Finset Real

variable {n : ℕ} [NeZero n]

def side (i : Fin n) := vertex n (i+1) - vertex n i

def delta (i : Fin n) : space n →L[ℝ] Plane := read (i+1) - read i

theorem delta_apply (i : Fin n) (x : space n) :
    delta i x = x.val (i+1) - x.val i := rfl

def movedSide (i : Fin n) (x : space n) :=
  (vertex n (i+1) + read (i+1) x) - (vertex n i + read i x)

theorem movedSide_eq (i : Fin n) (x : space n) :
    movedSide i x = side i + delta i x := by
  simp only [movedSide,side,delta,_root_.sub_apply]
  abel

theorem turn_angle (hn : 3 ≤ n) : angle (1 : Fin n) = 2 * (π/n) := by
  rw [angle,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Nat.cast_one,mul_one,mul_div_assoc]

theorem shifted_side (i j : Fin n) : shift i (side j) = side (i+j) := by
  simp only [side,map_sub,shift_vertex,add_assoc]

theorem side_unit (hn : 3 ≤ n) (i : Fin n) : ‖side i‖ = 1 := by
  have hv : vertex n (i+1) = shift (1 : Fin n) (vertex n i) := by
    rw [shift_vertex,add_comm]
  have h := radius_pos hn
  have hs : sin (π/n) ≠ 0 := by intro hs; simp [radius,hs] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [side,norm_sub_sq_real,vertex_norm hn,vertex_norm hn,hv,shift,rotation_apply,rot_apply,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    J_inner_self,vertex_norm hn,turn_angle hn,cos_two_mul',radius]
  field_simp
  linear_combination -2 * (cos_sq_add_sin_sq (π/n))

theorem laplacian_side (i : Fin n) :
    side (i-1) - side i = (2-2*cos (angle (1:Fin n))) • vertex n i := by
  have h₁ : vertex n (i+1) = shift (1:Fin n) (vertex n i) := by rw [shift_vertex,add_comm]
  have h₂ : vertex n (i-1) = shift (-(1:Fin n)) (vertex n i) := by
    rw [shift_vertex,sub_eq_neg_add]
  simp only [side,sub_add_cancel,h₁,h₂,shift,rotation_apply,rot_apply,(angle_neg _).1,(angle_neg _).2]
  module

def lengthDiff (i : Fin n) : space n →L[ℝ] ℝ :=
  (innerSL ℝ (side i)).comp (delta i)

def angleDiff (i : Fin n) : space n →L[ℝ] ℝ :=
  (innerSL ℝ (J (side i))).comp (delta i)

theorem lengthDiff_apply (i : Fin n) (x : space n) :
    lengthDiff i x = inner ℝ (side i) (delta i x) := rfl

theorem angleDiff_apply (i : Fin n) (x : space n) :
    angleDiff i x = inner ℝ (J (side i)) (delta i x) := rfl

theorem angleDiff_sum (x : space n) : ∑ i, angleDiff i x = 0 := by
  let f (i : Fin n) := inner ℝ (J (side (i-1))) (x.val i)
  have hf : ∑ i, inner ℝ (J (side i)) (x.val (i+1)) = ∑ i, f i := by
    simpa only [f,Equiv.coe_addRight,add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight (1:Fin n)) f
  simp only [angleDiff_apply,delta_apply,inner_sub_right]
  rw [sum_sub_distrib,hf,← sum_sub_distrib]
  simp only [f,← inner_sub_left,← map_sub,laplacian_side,map_smul,real_inner_smul_left,
    ← mul_sum,x.property.2,mul_zero]

theorem resolve_frame (u v : Plane) :
    inner ℝ u v • u + inner ℝ (J u) v • J u = ‖u‖^2 • v := by
  ext i
  fin_cases i <;> simp [J,Selection.turn,EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Fin.sum_univ_two] <;> ring

theorem delta_resolve (hn : 3 ≤ n) (i : Fin n) (x : space n) :
    lengthDiff i x • side i + angleDiff i x • J (side i) = delta i x := by
  rw [lengthDiff_apply,angleDiff_apply,resolve_frame,side_unit hn,one_pow,one_smul]

theorem delta_separate (x : space n) (hx : ∀ i, delta i x = 0) : x = 0 := by
  have h (i) : x.val (i+1) = x.val i := sub_eq_zero.mp (hx i)
  have hc (k : ℕ) : x.val (posIdx (k:ZMod n)) = x.val 0 := by
    induction k with
    | zero => simp [posIdx]
    | succ k ih => simp only [Nat.cast_succ,posIdx,map_add,map_one,h] at *;exact ih
  have hh (i : Fin n) : x.val i = x.val 0 := by
    simpa only [posIdx,ZMod.natCast_zmod_val,RingEquiv.symm_apply_apply] using
      hc ((ZMod.finEquiv n) i).val
  have hz := x.property.1
  simp only [hh,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ] at hz
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : x.val 0 = 0 := (smul_eq_zero.mp hz).resolve_left hn
  exact Subtype.ext (PiLp.ext (fun i => (hh i).trans he))

def mirrorEdges (hn : 3 ≤ n) : Mirror.Edges n ↥(space n) where
  length j := (lengthDiff (posIdx j)).toLinearMap
  direction j := (angleDiff (posIdx j)).toLinearMap
  rotation x := (Equiv.sum_comp (ZMod.finEquiv n).symm.toEquiv
    (fun i => angleDiff i x)).trans (angleDiff_sum x)
  separate x hl ha := by
    apply delta_separate
    intro i
    obtain ⟨j,rfl⟩ := (ZMod.finEquiv n).symm.surjective i
    change delta (posIdx j) x = 0
    have hl' : lengthDiff (posIdx j) x = 0 := hl j
    have ha' : angleDiff (posIdx j) x = 0 := ha j
    rw [← delta_resolve hn,hl',ha',zero_smul,zero_smul,add_zero]

end OrbitMark
end Polygon
