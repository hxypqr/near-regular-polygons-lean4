import Polygon.OrbitMarkAction

/-! # The cyclic fixed subspace is the dilation line

A cyclically fixed displacement is obtained by rotating its first
entry. The rotational constraint kills its tangential component, so
it is a scalar dilation and is fixed by every reflection as well.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Finset Module DihedralGroup

variable {n : ℕ}

def dilation (hn : 3 ≤ n) : space n :=
  ⟨WithLp.toLp 2 (vertex n),vertex_sum hn,by
    change ∑ i, inner ℝ (J (vertex n i)) (vertex n i) = 0
    simp [J_inner_self]⟩

theorem dilation_entry (hn : 3 ≤ n) (i : Fin n) :
    (dilation hn).val i = vertex n i := rfl

variable [NeZero n]

theorem dilation_ne (hn : 3 ≤ n) : dilation hn ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : space n => ‖x.val 0‖) h
  change ‖vertex n 0‖ = ‖(0:Plane)‖ at h0
  rw [vertex_norm hn,norm_zero] at h0
  exact (radius_pos hn).ne' h0

theorem dilation_fixed (hn : 3 ≤ n) (g : DihedralGroup n) :
    action n g (dilation hn) = dilation hn := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  obtain ⟨j,rfl⟩ := (perm g).surjective i
  exact (act_apply g (dilation hn) j).trans (ortho_vertex g j)

theorem cyclic_entries (x : space n) (h : ∀ a, action n (r a) x = x) (j : Fin n) :
    x.val j = shift j (x.val 0) := by
  have he := act_apply (r (ZMod.finEquiv n j)) x 0
  change (action n (r (ZMod.finEquiv n j)) x).val
    (posIdx (ZMod.finEquiv n j) + 0) = shift (posIdx (ZMod.finEquiv n j)) (x.val 0) at he
  simpa only [h,add_zero,posIdx,RingEquiv.symm_apply_apply] using he

theorem cyclic_fixed (hn : 3 ≤ n) (x : space n) (h : ∀ a, action n (r a) x = x) :
    ∃ t : ℝ, x = t • dilation hn := by
  have hi (j : Fin n) : inner ℝ (J (vertex n j)) (x.val j) =
      inner ℝ (J (vertex n 0)) (x.val 0) := by
    rw [cyclic_entries x h j,show vertex n j = shift j (vertex n 0) by
      rw [shift_vertex,add_zero],← shift_J,LinearIsometryEquiv.inner_map_map]
  have hz : inner ℝ (J (vertex n 0)) (x.val 0) = 0 := by
    have he : ∑ j, inner ℝ (J (vertex n j)) (x.val j) = 0 := x.property.2
    simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have hp := radius_pos hn
  have hz' : x.val 0 1 = 0 := by
    simp [vertex_coords,angle,J,Selection.inner_turn,Selection.wedge] at hz
    exact hz.resolve_left hp.ne'
  let t := x.val 0 0 / radius n
  have hv : x.val 0 = t • vertex n 0 := by
    ext i
    fin_cases i <;> simp [vertex_coords,angle,t,hz',div_mul_cancel₀ _ hp.ne']
  refine ⟨t,Subtype.ext (PiLp.ext (fun i => ?_))⟩
  change x.val i = t • vertex n i
  rw [cyclic_entries x h i,hv,map_smul,shift_vertex,add_zero]

theorem cyclic_fixed_all (hn : 3 ≤ n) (x : space n) (h : ∀ a, action n (r a) x = x)
    (g : DihedralGroup n) : action n g x = x := by
  obtain ⟨t,rfl⟩ := cyclic_fixed hn x h
  rw [map_smul,dilation_fixed]

end OrbitMark
end Polygon
