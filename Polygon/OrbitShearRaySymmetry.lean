import Polygon.OrbitShearRayReverse

/-! A change of dihedral labelling acts on the determinant checks.
An orientation reversal interchanges the two edge endpoints as well. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark DihedralGroup
local notation "det" => Polygon.Selection.wedge
variable {n : ℕ} [NeZero n] {K : Body} {p q : Plane}
  {w : List (Fin n)} {i : Fin n}

lemma det_ortho (g : DihedralGroup n) (p q : Plane) :
    det (ortho g p) (ortho g q) = if mirrorFlag g then -det p q else det p q := by
  have hh (x y : Plane) : det x y = inner ℝ (J x) y :=
    (Polygon.Selection.inner_turn x y).symm
  rw [hh,hh]
  cases g with
  | r k =>
    have ha : J (ortho (r k) p) = ortho (r k) (J p) := (shift_J _ _).symm
    rw [ha,LinearIsometryEquiv.inner_map_map]
    rfl
  | sr k =>
    have ha : J (ortho (sr k) p) = -ortho (sr k) (J p) := by
      simp only [ortho,LinearIsometryEquiv.trans_apply,shift_J,reflection_J,neg_neg]
    rw [ha,inner_neg_left,LinearIsometryEquiv.inner_map_map]
    rfl

lemma signs_ortho (g : DihedralGroup n) (h : signs 0 p q i) :
    signs 0 (ortho g p) (ortho g q) (Shear.edge g i) := by
  have hs (j : Fin n) :
      det (ortho g q) (point (perm g j) 0-ortho g p) =
      if mirrorFlag g then -det q (point j 0-p) else det q (point j 0-p) := by
    rw [point_zero,point_zero,← ortho_vertex,← map_sub,det_ortho]
  cases g with
  | r k =>
    have hh : Shear.edge (r k) i+1 = perm (r k) (i+1) := by
      simp [Shear.edge,mirrorFlag,perm,add_assoc]
    rw [signs,hh,show Shear.edge (r k) i = perm (r k) i from rfl,hs,hs]
    exact h
  | sr k =>
    have hh : Shear.edge (sr k) i+1 = perm (sr k) i := by
      simp [Shear.edge,mirrorFlag,perm]
      abel
    rw [signs,hh,show Shear.edge (sr k) i = perm (sr k) (i+1) from rfl,hs,hs]
    exact ⟨neg_neg_of_pos h.2,neg_pos.mpr h.1⟩

lemma move_copy (hn : 5 ≤ n) (g : DihedralGroup n) (w : List (Fin n)) (p : Plane) :
    move 0 (w.map (Shear.edge g)) (ortho g p) = ortho g (move 0 w p) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons,move,Function.comp_apply,ih,reflect_equivariant hn]

lemma Cuts.relabel (hn : 5 ≤ n) (g : DihedralGroup n) (h : Cuts 0 p q w) :
    Cuts 0 (ortho g p) (ortho g q) (w.map (Shear.edge g)) := by
  induction w generalizing p with
  | nil =>
    intro a i b he
    have hh := congrArg List.length he
    simp at hh
  | cons i w ih =>
    obtain ⟨ha,hb⟩ := (cuts_cons _).mp h
    rw [List.map_cons,cuts_cons,move_copy hn,reflect_equivariant hn]
    refine ⟨?_,ih hb⟩
    rw [Across,reflect_equivariant hn,← map_sub]
    exact signs_ortho g ha

lemma Through.copy (hn : 5 ≤ n) (hK : Regular n K)
    {L L' : Leg n} {g : DihedralGroup n} {rev : Bool} (h : Through L 0)
    (hc : Copy L L' g rev) : Through L' 0 := by
  rw [Through,hc.word,hc.start,hc.finish,point_zero,point_zero,← ortho_vertex,← ortho_vertex]
  rw [Through,point_zero,point_zero] at h
  cases rev with
  | false => exact h.relabel hn g
  | true => exact (h.reverse (regular (by omega) hK)).relabel hn g

end Polygon.Transfer.Shear.Billiard
