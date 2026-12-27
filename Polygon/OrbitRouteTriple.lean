import Polygon.OrbitRouteEdges

/-! # An obtuse corner does not permit three alternating impacts

Projection onto the middle edge has the same signed speed before and
after reflection. A return to the first adjacent edge would reverse it. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body} {i j k : Fin n}
    {p q r v : Plane} {s t : ℝ}

lemma tangent_speed (i : Fin n) (v : Plane) :
    inner ℝ (movedSide i x) (reflect x i v) = inner ℝ (movedSide i x) v := by
  by_cases h : movedSide i x = 0
  · simp [reflect,h]
  have he := norm_ne_zero_iff.mpr h
  rw [reflect,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  ring

lemma mirror_speed (i : Fin n) (v : Plane) : ‖reflect x i v‖ = ‖v‖ := by
  have hh := bounce_dist 0 (movedSide i x) v 0
  simpa [bounce,reflect] using hh

namespace NearTable
variable (H : NearTable x K)
include H

lemma ordered (hp : p ∈ edge x i) (hq : q ∈ edge x (i+1)) :
    0 < inner ℝ (movedSide i x) (q-p) ∧ 0 < inner ℝ (movedSide (i+1) x) (q-p) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  obtain ⟨c,d,hc,hd,hcd,rfl⟩ := hq
  have he : (c • point (i+1) x + d • point (i+1+1) x) -
      (a • point i x + b • point (i+1) x) = a • movedSide i x + d • movedSide (i+1) x := by
    rw [show movedSide i x = point (i+1) x - point i x from rfl,
      show movedSide (i+1) x = point (i+1+1) x - point (i+1) x from rfl,
      show c = 1-d by linarith,show b = 1-a by linarith]
    module
  rw [he]
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have h₀ := H.obtuse i
  have h₁ : 0 < inner ℝ (movedSide (i+1) x) (movedSide i x) := by
    rw [real_inner_comm]
    exact h₀
  constructor <;> positivity

lemma adjacent (hp : p ∈ edge x i) (hq : line p v t ∈ edge x j) (hf : Flight K p v t)
    (hd : dist p (line p v t) < 3/4) : j = i+1 ∨ i = j+1 := by
  have hne : j ≠ i := by
    intro hj
    subst j
    have hh := (H.strict _).mp (hf.inside _ ⟨half_pos hf.pos,half_lt_self hf.pos⟩) i
    have he := H.hit_eq hq
    rw [line,map_add,map_smul,smul_eq_mul,H.hit_eq hp] at hh he
    linarith
  by_contra! h
  exact hd.not_ge (H.gap ⟨hne,h.1,Ne.symm h.2⟩ hp hq)

lemma no_return (h : j = i+1 ∨ i = j+1) (hp : p ∈ edge x i)
    (hq : q ∈ edge x j) (hr : r ∈ edge x i) (hs : 0 < s) (ht : 0 < t)
    (he : q = line p v s) (he' : r = line q (reflect x j v) t) : False := by
  have hsign : 0 < inner ℝ (movedSide j x) (q-p) ∧
      0 < inner ℝ (movedSide j x) (q-r) ∨
      0 < inner ℝ (movedSide j x) (p-q) ∧ 0 < inner ℝ (movedSide j x) (r-q) := by
    rcases h with hj|hj
    · subst j
      exact Or.inl ⟨(H.ordered hp hq).2,(H.ordered hr hq).2⟩
    · subst i
      exact Or.inr ⟨(H.ordered hq hp).1,(H.ordered hq hr).1⟩
  have h₁ : inner ℝ (movedSide j x) (q-p) = s*inner ℝ (movedSide j x) v := by
    rw [he,line,add_sub_cancel_left,real_inner_smul_right]
  have h₂ : inner ℝ (movedSide j x) (r-q) = t*inner ℝ (movedSide j x) v := by
    rw [he',line,add_sub_cancel_left,real_inner_smul_right,tangent_speed]
  rcases hsign with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · rw [h₁] at h₃
    rw [← neg_sub r,inner_neg_right,h₂] at h₄
    exact (mul_pos ht (pos_of_mul_pos_right h₃ hs.le)).not_ge (by linarith)
  · rw [h₂] at h₄
    rw [← neg_sub q,inner_neg_right,h₁] at h₃
    exact (mul_pos hs (pos_of_mul_pos_right h₄ ht.le)).not_ge (by linarith)

lemma two_apart (i : Fin n) : Apart i (i+1+1) := by
  refine ⟨(H.successive i).2,(H.successive (i+1)).1,?_⟩
  have hn := H.high
  intro he
  rw [add_assoc,add_assoc] at he
  have hz := congrArg Fin.val (add_left_cancel (he.trans (add_zero i).symm))
  rw [Fin.val_add,Fin.val_add,Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 1+1 < n),Nat.mod_eq_of_lt (by omega : 1+(1+1) < n)] at hz
  omega

lemma triple (hp : p ∈ edge x i)
    (hs : Flight K p v s) (hq : line p v s ∈ edge x j)
    (ht : Flight K (line p v s) (reflect x j v) t)
    (hr : line (line p v s) (reflect x j v) t ∈ edge x k) :
    3/4 ≤ s*‖v‖ + t*‖v‖ := by
  let q := line p v s
  let r := line q (reflect x j v) t
  have h₁ : dist p q = s * ‖v‖ := flight_norm hs.pos
  have h₂ : dist q r = t * ‖v‖ := (flight_norm ht.pos).trans (by rw [mirror_speed])
  rw [← h₁,← h₂]
  by_contra! h
  have h₃ := H.adjacent hp hq hs (by linarith [dist_nonneg (x:=q) (y:=r)])
  have h₄ := H.adjacent hq hr ht (by linarith [dist_nonneg (x:=p) (y:=q)])
  have hne : i ≠ k := by
    intro he
    subst k
    exact H.no_return h₃ hp hq hr hs.pos ht.pos rfl rfl
  have ha : 3/4 ≤ dist p r := by
    rcases h₃ with hj|hj <;> rcases h₄ with hk|hk
    · apply H.gap _ hp hr
      rw [hk,hj]
      exact H.two_apart _
    · exact (hne (add_right_cancel (hj.symm.trans hk))).elim
    · exact (hne (hj.trans hk.symm)).elim
    · rw [dist_comm]
      apply H.gap _ hr hp
      rw [hj,hk]
      exact H.two_apart _
  exact h.not_ge (ha.trans (dist_triangle p q r))

end NearTable
end Polygon.Transfer.Shear.Billiard
