import Polygon.OrbitRouteContinue

/-! # One wall on a disk disjoint from the tips

An obtuse corner forces points on its two sides to be at least
as far apart as either point is from the vertex. Together with
the global separation of nonadjacent sides, this gives a true
half-plane chart around each sufficiently small disk. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray Metric Filter Topology
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p q y : Plane}
    {i j : Fin n} {r : ℝ}

namespace NearTable
variable (H : NearTable z K)
include H

lemma adjacent_dist (hp : p ∈ edge z i) (hq : q ∈ edge z (i+1)) :
    dist p (point (i+1) z) ≤ dist p q ∧ dist q (point (i+1) z) ≤ dist p q := by
  let o := point (i+1) z
  have ha : 0 ≤ inner ℝ (o-p) (q-o) := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
    obtain ⟨c,d,hc,hd,hcd,rfl⟩ := hq
    have he : o - (a • point i z + b • point (i+1) z) = a • movedSide i z := by
      rw [show movedSide i z = point (i+1) z-point i z from rfl,show b = 1-a by linarith]
      unfold o
      module
    have hf : (c • point (i+1) z + d • point (i+1+1) z)-o = d • movedSide (i+1) z := by
      rw [show movedSide (i+1) z = point (i+1+1) z-point (i+1) z from rfl,
        show c = 1-d by linarith]
      unfold o
      module
    rw [he,hf,real_inner_smul_left,real_inner_smul_right]
    exact (mul_pos ha (mul_pos hd (H.obtuse i))).le
  have he := norm_add_sq_real (o-p) (q-o)
  rw [show o-p+(q-o)=q-p by abel] at he
  change dist p o ≤ dist p q ∧ dist q o ≤ dist p q
  rw [dist_comm p q,dist_comm p o,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg ‖q-o‖]) (norm_nonneg _),
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖o-p‖]) (norm_nonneg _)⟩

lemma only_edge (hp : p ∈ edge z i) (hq : q ∈ edge z j)
    (hd : dist p q < 3/4) (hc : ∀ k, dist p q < dist p (point k z)) : j = i := by
  by_contra h
  by_cases h₁ : j = i+1
  · subst j
    exact (hc _).not_ge (H.adjacent_dist hp hq).1
  by_cases h₂ : j+1 = i
  · subst i
    have he := (H.adjacent_dist hq hp).2
    rw [dist_comm q p] at he
    exact (hc _).not_ge he
  exact hd.not_ge (H.gap ⟨h,h₁,h₂⟩ hp hq)

lemma wall_entry (hp : p ∈ edge z i) (hr : r ≤ 3/4) (hv : ∀ j, r ≤ dist p (point j z))
    (hq : q ∈ ball p r) (hf : face z i q < 1) : q ∈ interior K.pts := by
  have hi := H.hit_eq hp
  let v := q-p
  have hd : Departure z K p v := by
    refine ⟨H.member hp,fun j => ?_⟩
    rcases eq_or_ne i j with rfl|hne
    · exact .inr (by rw [show v=q-p by rfl,map_sub,hi];linarith)
    exact .inl (H.hit_strict hne hp)
  have he : line p v 1 = q := by simp [line,v]
  have hm (u : Plane) (hu : u ∈ frontier K.pts) (hh : dist p u < r) : u ∈ edge z i := by
    obtain ⟨j,hj⟩ := H.frontier_side hu (fun j h => (hh.trans_le (hv j)).ne (by rw [h]))
    exact H.only_edge hp hj (hh.trans_le hr) (fun j => hh.trans_le (hv j)) ▸ hj
  have hdist : dist p q < r := by rw [dist_comm];exact hq
  by_cases hk : q ∈ K.pts
  · by_contra hg
    exact hf.ne (H.hit_eq (hm _ ⟨subset_closure hk,hg⟩ hdist))
  obtain ⟨t,ht,ht'⟩ := H.first_exit hd zero_le_one (he.symm ▸ hk)
  have hu : dist p (line p v t) < r := by
    rw [flight_norm ht'.pos]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.le).trans_lt (by rwa
      [show v=q-p by rfl,←dist_eq_norm,dist_comm])
  have hj := H.hit_eq (hm _ ht'.ends hu)
  rw [line,map_add,map_smul,smul_eq_mul,hi] at hj
  linarith [mul_neg_of_pos_of_neg ht'.pos ((hd.2 i).resolve_left hi.not_lt)]

lemma wall_closed (hp : p ∈ edge z i) (hr : r ≤ 3/4) (hv : ∀ j, r ≤ dist p (point j z))
    (hq : q ∈ ball p r) : q ∈ K.pts ↔ face z i q ≤ 1 := by
  refine ⟨fun h => (H.inside q).mp h i,fun h => ?_⟩
  rcases h.eq_or_lt with ht|ht
  · by_contra hq'
    have hc : ContinuousAt (fun t : ℝ => (1-t) • q) 0 := by fun_prop
    have hh := hc.eventually (isOpen_ball.inter K.compact.isClosed.isOpen_compl |>.mem_nhds
      (show (1-(0:ℝ)) • q ∈ ball p r ∩ K.ptsᶜ by simpa using And.intro hq hq'))
    obtain ⟨t,⟨hb,hc⟩,ht'⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and
      self_mem_nhdsWithin).exists
    change 0 < t at ht'
    apply hc
    exact interior_subset (H.wall_entry hp hr hv hb (by rw [map_smul,smul_eq_mul,ht];linarith))
  exact interior_subset (H.wall_entry hp hr hv hq ht)

end NearTable
end Polygon.Transfer.Shear.Billiard
