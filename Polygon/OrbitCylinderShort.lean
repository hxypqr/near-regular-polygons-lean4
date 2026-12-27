import Polygon.OrbitCylinderGap
import Polygon.OrbitCylinderBeam

/-! # A nonempty reflection list forces length at least two -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {K : Body} {i j : Fin n}
    {v p q : Plane} {t : ℝ} {w : List (Fin n)}

lemma depart_face (H : Arena (0 : space n) K) (hf : Flight K p v t)
    (ha : face 0 i p = 1) (hb : face 0 i (line p v t) = 1) : False := by
  have hh := (H.strict _).mp (hf.inside _ ⟨half_pos hf.pos,half_lt_self hf.pos⟩) i
  rw [line,map_add,map_smul,smul_eq_mul] at hh hb
  linarith

lemma flight_norm (hp : 0 < t) : dist p (line p v t) = t*‖v‖ := by
  rw [dist_comm,dist_eq_norm,line,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp]

lemma reflect_norm (hn : 5 ≤ n) (i : Fin n) (v : Plane) : ‖reflect 0 i v‖ = ‖v‖ := by
  have h : reflect 0 i v = Core.beam i 0 v := by rw [reflect,Core.beam];simp
  rw [h,Core.beam_base hn,norm_neg,LinearIsometryEquiv.norm_map]

lemma from_edge (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Trip 0 K (point j 0) p v t w) (hp : p ∈ edge 0 i) :
    1 ≤ t * ‖v‖ := by
  induction h generalizing i with
  | stop hf he _ =>
    have hu : face 0 i (point j 0) ≠ 1 := by
      rw [← he]
      exact depart_face H hf (H.hit_eq hp)
    have hi : j ≠ i := fun hj => hu (hj.symm ▸ (H.ends i).1)
    have he' : j ≠ i+1 := by intro hj; apply hu; rw [hj]; exact (H.ends i).2
    have ht := unit_gap hn hi he' hp
    rw [← he,dist_comm,flight_norm hf.pos] at ht
    exact ht
  | step hf he _ ih =>
    have ht := ih he
    rw [reflect_norm hn] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hf.pos.le) (norm_nonneg _))

theorem length_two (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Trip 0 K (point j 0) (point i 0) v t w) (hw : w ≠ []) :
    2 ≤ t * ‖v‖ := by
  cases h with
  | stop => contradiction
  | @step _ _ _ s k l hf he ht =>
    have hu : face 0 k (point i 0) ≠ 1 := fun h => depart_face H hf h (H.hit_eq he)
    have hi : i ≠ k := by intro h; apply hu;rw [h];exact (H.ends k).1
    have hi' : i ≠ k+1 := by intro h; apply hu;rw [h];exact (H.ends k).2
    have h₁ := unit_gap hn hi hi' he
    rw [flight_norm hf.pos] at h₁
    have h₂ := from_edge hn H ht he
    rw [reflect_norm hn] at h₂
    linarith

theorem direct (hn : 5 ≤ n) (hK : Regular n K) {L : Leg n} (ht : Trajectory K L 0)
    (hl : L.length 0 < 2) : L.word = [] := by
  by_contra hw
  have he := length_two hn (regular (by omega) hK) ht hw
  rw [one_mul] at he
  exact hl.not_ge he

end Polygon.Transfer.Shear.Billiard

