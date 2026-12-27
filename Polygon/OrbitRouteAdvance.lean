import Polygon.OrbitRoutePacketDirections

/-! # First forward hit in a moving polygon

The start can be an interior point or a vector directed strictly
inward on each active side. The first exit time is computed by the
minimum of the positive supporting-line intersection times. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v : Plane} {t : ℝ}

def Departure (z : space n) (K : Body) (p v : Plane) : Prop :=
  p ∈ K.pts ∧ ∀ i, face z i p < 1 ∨ face z i v < 0

namespace Arena
variable (H : Arena z K)
include H

lemma depart_interior (hp : p ∈ interior K.pts) (v : Plane) : Departure z K p v :=
  ⟨interior_subset hp,fun i => Or.inl ((H.strict p).mp hp i)⟩

lemma depart_clear (hd : Departure z K p v) (ht : 0 < t) : clear z p (line p v t) := by
  intro i
  rcases hd.2 i with h|h
  · exact .inl h
  right
  rw [line,map_add,map_smul,smul_eq_mul]
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht h)).trans_le ((H.inside _).mp hd.1 i)

theorem straight_inside (hd : Departure z K p v) (he : line p v t ∈ K.pts) :
    ∀ s ∈ Ioo 0 t, line p v s ∈ interior K.pts := by
  intro s hs
  have ht := hs.1.trans hs.2
  have hr : s/t ∈ Ioo (0:ℝ) 1 := ⟨div_pos hs.1 ht,(div_lt_one ht).mpr hs.2⟩
  have h := H.open_interval hd.1 he (H.depart_clear hd ht) hr
  rw [line,smul_add,smul_smul,div_mul_cancel₀ _ ht.ne'] at h
  convert h using 1
  unfold line
  module

theorem first_exit (hd : Departure z K p v) (ht : 0 ≤ t) (he : line p v t ∉ K.pts) :
    ∃ s : ℝ, s < t ∧ Flight K p v s := by
  classical
  let S := Finset.univ.filter fun i => 0 < face z i v
  let τ (i : Fin n) := (1-face z i p) / face z i v
  rw [H.inside] at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [line,map_add,map_smul,smul_eq_mul] at hi
  have h₀ := (H.inside p).mp hd.1
  have hi' : 0 < face z i v :=
    pos_of_mul_pos_right (by linarith [h₀ i] : 0 < t * face z i v) ht
  have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S τ ⟨i,him⟩
  have hj' := (Finset.mem_filter.mp hj).2
  have hjp : face z j p < 1 := (hd.2 j).resolve_right hj'.not_gt
  have hs : 0 < τ j := div_pos (sub_pos.mpr hjp) hj'
  have hst : τ j < t := (hmin i him).trans_lt ((div_lt_iff₀ hi').mpr (by linarith))
  refine ⟨τ j,hst,H.flight hd.1 hs ?_ (H.depart_clear hd hs)⟩
  rw [frontier,K.compact.isClosed.closure_eq]
  constructor
  · apply (H.inside _).mpr
    intro k
    rw [line,map_add,map_smul,smul_eq_mul]
    by_cases hk : 0 < face z k v
    · have hl := (le_div_iff₀ hk).mp (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
      linarith
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.mp hk))).trans
      (h₀ k)
  intro h
  have hlt := (H.strict _).mp h j
  rw [line,map_add,map_smul,smul_eq_mul,show τ j = _ / face z j v from rfl,
    div_mul_cancel₀ _ hj'.ne'] at hlt
  linarith

theorem reflect_departure {i : Fin n} (hf : Flight K p v t) (he : line p v t ∈ edge z i) :
    Departure z K (line p v t) (reflect z i v) := by
  refine ⟨H.member he,fun j => ?_⟩
  rcases eq_or_ne i j with rfl|h
  · right
    rw [H.reflect_face,neg_lt_zero]
    have hb := H.hit_eq he
    have hc := (H.strict _).mp (hf.inside _ ⟨half_pos hf.pos,half_lt_self hf.pos⟩) i
    rw [line,map_add,map_smul,smul_eq_mul] at hb hc
    exact pos_of_mul_pos_right (by linarith : 0 < t*face z i v) hf.pos.le
  exact .inl (H.hit_strict h he)

theorem frontier_side (hp : p ∈ frontier K.pts) (hne : ∀ i, p ≠ point i z) :
    ∃ i, p ∈ edge z i := by
  rw [H.region,H.oriented.frontier_eq] at hp
  obtain ⟨i,a,b,ha,hb,he,hh⟩ := mem_iUnion.mp hp
  refine ⟨i,a,b,ha.lt_of_ne ?_,hb.lt_of_ne ?_,he,hh⟩
  · intro h
    apply hne (i+1)
    rw [← hh,←h,show b = 1 by linarith,zero_smul,zero_add,one_smul]
    rfl
  intro h
  apply hne i
  rw [← hh,←h,show a = 1 by linarith,zero_smul,add_zero,one_smul]
  rfl

end Arena
end Polygon.Transfer.Shear.Billiard
