import Polygon.OrbitShearOrbitFrame

/-! # Availability passes through every geometric junction -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Atlas
open OrbitMark Real
variable {n : ℕ} [NeZero n] {D : Atlas n} {L : ℝ}

lemma along.developed (hn : 5 ≤ n) (hr : D.Reflects) (w : List (Fin n)) {i : Fin n}
    (j : Fin n) {x y : Plane} (hne : x ≠ y)
    (h : D.along (InnerProductGeometry.angle (side i) (x-y)) L) :
    D.along (InnerProductGeometry.angle (side j) (develop w x-develop w y)) L := by
  have hm : 3 ≤ n := by omega
  induction w generalizing j with
  | nil => exact h.frame hn hr j (sub_ne_zero.mpr hne)
  | cons k w ih =>
    have e := (ih k).mirror hn
    have ht : reflectSide k 0 (develop w x) ≠ reflectSide k 0 (develop w y) := by
      apply dist_pos.mp
      rw [mirror_dist hm]
      exact dist_pos.mpr ((iso hm w).injective.ne hne)
    exact e.frame hn hr j (sub_ne_zero.mpr ht)

lemma along.incoming_to_outgoing (hn : 5 ≤ n) (hr : D.Reflects) {p : Leg n}
    {i : Fin n} (h : D.along (InnerProductGeometry.angle (side i) (incoming p)) L) :
    D.along (bearing p) L := by
  rw [incoming,develop_eq] at h
  have hm : 3 ≤ n := by omega
  have hne : develop p.word.reverse (point p.start 0) ≠ point p.finish 0 := by
    apply dist_pos.mp
    rw [develop_dist hm,List.reverse_reverse,← develop_eq]
    exact dist_pos.mpr p.nonzero.symm
  have he := h.developed hn hr p.word p.start hne
  have hz : develop p.word (develop p.word.reverse (point p.start 0)) = point p.start 0 :=
    (iso hm p.word).apply_symm_apply _
  rw [hz,← develop_eq] at he
  have e := he.reverse hn hr (sub_ne_zero.mpr p.nonzero.symm)
  rw [neg_sub] at e
  exact e

theorem along.passage (hn : 5 ≤ n) (hr : D.Reflects) {p q : Leg n}
    (hg : Geometric p q) (h : D.along (bearing q) L) : D.along (bearing p) L :=
  along.incoming_to_outgoing hn hr (h.pole hn hr (s:=
    InnerProductGeometry.angle (side q.start) (incoming p)) hg)

end Polygon.Transfer.Shear.Axis.Atlas

