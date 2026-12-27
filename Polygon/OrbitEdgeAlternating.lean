import Polygon.OrbitEdge

/-! # The alternating angular displacement on the marked slice

For even n, displace alternate vertices radially in opposite senses and
remove the centroid. Each edge then has a purely angular first variation.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Module Finset Real Mirror.Tangent

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem cos_half_pos (hn : 3 ≤ n) : 0 < cos (π/n) := by
  have hp : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact cos_pos_of_mem_Ioo
    ⟨lt_trans (by linarith [pi_pos] : -(π/2) < 0) (by positivity),
      div_lt_div_of_pos_left pi_pos (by norm_num) hp⟩

theorem turn_tan (hn : 3 ≤ n) :
    sin (angle (1:Fin n)) = tan (π/n) * (1+cos (angle (1:Fin n))) ∧
    cos (angle (1:Fin n)) - 1 = -tan (π/n) * sin (angle (1:Fin n)) := by
  have hc := cos_half_pos hn
  rw [turn_angle hn,sin_two_mul,cos_two_mul,tan_eq_sin_div_cos]
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination 2 * cos_sq_add_sin_sq (π/n)

theorem normal_side (hn : 3 ≤ n) (i : Fin n) :
    J (side i) = (-tan (π/n)) • (vertex n (i+1) + vertex n i) := by
  have hv : vertex n (i+1) = shift (1:Fin n) (vertex n i) := by rw [shift_vertex,add_comm]
  have hs := (turn_tan hn).1
  have hc := (turn_tan hn).2
  rw [side,hv,shift,rotation_apply,rot_apply,map_sub,map_add,map_smul,map_smul,J_sq]
  rw [show cos (angle (1:Fin n)) • J (vertex n i) + sin (angle (1:Fin n)) • -vertex n i -
      J (vertex n i) = (cos (angle (1:Fin n))-1) • J (vertex n i) -
      sin (angle (1:Fin n)) • vertex n i by module,hc,hs]
  module

def pulse (i : Fin n) :=
  (signs n (ZMod.finEquiv n i) * tan (π/n)) • vertex n i

def offset (n : ℕ) [NeZero n] := (n:ℝ)⁻¹ • ∑ i : Fin n, pulse i

def alternating (hn : 3 ≤ n) : space n := by
  refine ⟨WithLp.toLp 2 (fun i => pulse i - offset n),?_,?_⟩
  · have hm : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    change ∑ i : Fin n, (pulse i - offset n) = 0
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,offset,← Nat.cast_smul_eq_nsmul ℝ,
      smul_inv_smul₀ hm,sub_self]
  · change ∑ i : Fin n, inner ℝ (J (vertex n i)) (pulse i - offset n) = 0
    simp only [pulse,inner_sub_right,inner_smul_right,J_inner_self,mul_zero,zero_sub,
      sum_neg_distrib,← sum_inner,← map_sum,vertex_sum hn,map_zero,inner_zero_left,neg_zero]

theorem alternating_delta (hn : 3 ≤ n) (he : Even n) (i : Fin n) :
    delta i (alternating hn) = signs n (ZMod.finEquiv n i) • J (side i) := by
  change (pulse (i+1) - offset n) - (pulse i - offset n) = _
  rw [sub_sub_sub_cancel_right,pulse,pulse,map_add,map_one,signs_next he,normal_side hn]
  module

theorem alternating_spec (hn : 3 ≤ n) (he : Even n) :
    (mirrorEdges hn).IsAlternatingVector (alternating hn) := by
  constructor
  · intro j
    change lengthDiff (posIdx j) (alternating hn) = 0
    rw [lengthDiff_apply,alternating_delta hn he,inner_smul_right,real_inner_comm,
      J_inner_self,mul_zero]
  · intro j
    change angleDiff (posIdx (j : ZMod n)) (alternating hn) = (-1)^j
    rw [angleDiff_apply,alternating_delta hn he,inner_smul_right,real_inner_self_eq_norm_sq,
      J_norm,side_unit hn,one_pow,mul_one,posIdx,RingEquiv.apply_symm_apply,signs_cast he]

theorem mirror_transverse (hn : 5 ≤ n) :
    (mirrorEdges (show 3 ≤ n by omega)).Transverse (mirrorEdges (show 3 ≤ n by omega)).chord := by
  rcases Nat.even_or_odd n with he|ho
  · have ht := alternating_spec (show 3 ≤ n by omega) he
    exact .inr ⟨_,ht,(mirrorEdges (by omega)).chord_ne_zero hn ht⟩
  · exact .inl ho

end OrbitMark
end Polygon
