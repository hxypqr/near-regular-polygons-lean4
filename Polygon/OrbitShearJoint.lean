import Polygon.OrbitShearReflect
import Polygon.OrbitShearAngles

/-! A geometric joint on either sheet forces the two ray lengths
to have the same square class. This proof uses the actual joint
angles in the trace formula, without a cylinder decomposition. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real Unfolding OrbitMark

variable {n : ℕ} {s t a b : ℝ}

lemma Angular.of_pole (hn : 5 ≤ n)
    (h : cos (π^2 / wedge n) = cos (π*s / wedge n)) : Angular n s := by
  have hn' : 3 ≤ n := by omega
  have hw := wedge_pos hn
  obtain ⟨k,hk⟩ := Real.cos_eq_cos_iff.mp h
  have ha : Angular n ((k:ℝ)*(wedge n+wedge n)) :=
    ((Angular.corner hn').add hn' (Angular.corner hn')).int hn' k
  rcases hk with h|h
  · have he : s = k*(wedge n + wedge n) + π := by
      field_simp at h
      linarith
    exact he ▸ ha.add hn' (Angular.pi n)
  have he : s = k*(wedge n + wedge n) - π := by
    field_simp at h
    linarith
  exact he ▸ ha.sub hn' (Angular.pi n)

lemma same_class (hb : b ≠ 0) (hh : b^2 ∈ ground n) (hm : a*b ∈ ground n) :
    ∃ c : ground n, a^2 = b^2*c.val^2 := by
  exact ⟨⟨a*b/b^2,(ground n).div_mem hm hh⟩,by dsimp;field_simp⟩

lemma strict (hn : 5 ≤ n) (ha : Ray n a s) (hb : Ray n b t)
    (hh : b^2 ∈ ground n) (hb' : b ≠ 0)
    (hs : s ∈ Set.Ioo 0 (wedge n)) (ht : t ∈ Set.Ioo 0 (wedge n))
    (hd : ¬ ∃ c : ground n, a^2 = b^2*c.val^2) : StrictJoint n s t := by
  have hn' : 3 ≤ n := by omega
  refine ⟨hs,ht,?_,?_⟩
  · intro h
    rw [sub_eq_add_neg] at h
    exact hd (same_class hb' hh ((ha.mul hn' hb.neg).reduce hn' (Angular.of_pole hn h)))
  intro h
  exact hd (same_class hb' hh ((ha.mul hn' hb).reduce hn' (Angular.of_pole hn h)))

variable [NeZero n]

theorem strict_joint (hn : 5 ≤ n) (p q : Leg n) (j : Fin n)
    (hs : InnerProductGeometry.angle (side j) (incoming p) ∈ Set.Ioo 0 (wedge n))
    (ht : InnerProductGeometry.angle (side j) (outgoing q) ∈ Set.Ioo 0 (wedge n))
    (hd : ¬ ∃ c : ground n, p.length 0 ^ 2 = q.length 0 ^ 2 * c.val^2) :
    StrictJoint n (InnerProductGeometry.angle (side j) (incoming p))
      (InnerProductGeometry.angle (side j) (outgoing q)) := by
  have hm : 3 ≤ n := by omega
  have hh := Ray.of_vector hm (side_mem hm j) (side_unit hm j) (incoming_mem hm p)
  rw [incoming_norm hm] at hh
  exact strict hn hh (Ray.of_vector hm (side_mem hm j) (side_unit hm j) (outgoing_mem hm q))
    (length_square hm q) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr q.nonzero)) hs ht hd

end Polygon.Transfer.Shear
