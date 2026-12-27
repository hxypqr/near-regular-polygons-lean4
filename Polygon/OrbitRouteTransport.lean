import Polygon.OrbitRouteContactArc

/-! # Contact cancellation preserves the entire moving length function

A pair of equal reflections cancels in every marked polygon. An initial
gliding reflection fixes the starting vertex in every marked polygon.
This yields a functional identity of lengths, stronger than equality
of first variations at the reference point. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Contacts
open Real Set OrbitMark
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i j k : Fin n}
    {p q : Plane} {w : List (Fin n)} {t : ℝ}

theorem reduce_moving (h : Contacts z p q w t) :
    ∃ l, Contacts z p q l t ∧ Separate l ∧ l.length ≤ w.length ∧
      ∀ (u : space n) y, Path.iso u l y = Path.iso u w y := by
  induction h with
  | straight hs => exact ⟨[],.straight hs,trivial,le_rfl,fun _ _ => rfl⟩
  | @hit p a q i w s t ha hs h ih =>
    obtain ⟨l,hl,hsep,hlen,he⟩ := ih
    by_cases hh : Separate (i::l)
    · refine ⟨i::l,.hit ha hs hl,hh,by simp [hlen],fun u y => ?_⟩
      change reflectSide i u (Path.iso u l y) = reflectSide i u (Path.iso u w y)
      rw [he]
    cases l with
    | nil => exact (hh trivial).elim
    | cons j l =>
      have hij : i = j := by by_contra he;exact hh ⟨he,hsep⟩
      subst j
      cases hl with
      | @hit _ b _ _ _ r u hb hr h' =>
        refine ⟨l,(h'.prepend hr).prepend hs,hsep.tail,?_,fun u y => ?_⟩
        · simp only [List.length_cons] at hlen ⊢
          omega
        · change _ = reflectSide i u (Path.iso u w y)
          rw [←he]
          exact (bounce_twice _ _ _).symm


lemma reverse_eq {l : List (Fin n)} (h : ∀ q, Path.iso z l q = Path.iso z w q)
    (p : Plane) : Path.iso z l.reverse p = Path.iso z w.reverse p := by
  rw [Path.iso_reverse,Path.iso_reverse]
  apply (Path.iso z w).injective
  rw [← h]
  simp

lemma vertex_fixed (H : Arena (0:space n) K) (hi : face 0 i (point j 0) = 1)
    (u : space n) : reflectSide i u (point j u) = point j u := by
  by_cases h : j = i
  · subst j
    simp [reflectSide]
  by_cases he : j = i+1
  · subst j
    exact Core.fixed_end i u
  exact ((H.oriented.off i j h he).ne hi).elim

theorem pass_moving (H : Arena (0:space n) K)
    (hc : Contacts 0 (point j 0) (point k 0) w t)
    (hsep : Separate w) (he : dist (point j 0) (Path.iso 0 w (point k 0)) = t) :
    ∃ l : List (Fin n), Path.iso 0 l (point k 0) = Path.iso 0 w (point k 0) ∧
      (∀ u : space n, Path.iso u l.reverse (point j u) = Path.iso u w.reverse (point j u)) ∧
      Pass 0 (point j 0) (Path.iso 0 l (point k 0) - point j 0) l := by
  induction w generalizing t with
  | nil => exact ⟨[],rfl,fun _ => rfl,trivial⟩
  | cons i w ih =>
    rcases (H.bound i j).eq_or_lt with hi|hi
    · cases hc with
      | @hit _ a _ _ _ s t ha hs h =>
        have hg := remove_glide H (H.vertex j) (H.vertex k) hi ha hs h he
        obtain ⟨l,he',hr,hpass⟩ := ih (h.prepend hs) hsep.tail (by rw [hg,he])
        refine ⟨l,he'.trans hg,fun u => ?_,hpass⟩
        rw [hr,List.reverse_cons,Path.iso_append]
        change _ = Path.iso u w.reverse (reflectSide i u (point j u))
        rw [vertex_fixed H hi]
    refine ⟨_,rfl,fun _ => rfl,hc.pass H (H.vertex k) hsep ?_ he ?_ one_pos⟩
    · intro j l h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact hi
    · simp [Transfer.Ray.line]

theorem moving (H : Arena (0:space n) K)
    (hc : Contacts 0 (point j 0) (point k 0) w t)
    (he : dist (point j 0) (Path.iso 0 w (point k 0)) = t) (ht : 0 < t) :
    ∃ M : Leg n, M.start = j ∧ M.finish = k ∧ PhysicalLeg K M 0 ∧
      unfolded k M.word 0 = Path.iso 0 w (point k 0) ∧
      (∀ u : space n, unfolded j M.word.reverse u = Path.iso u w.reverse (point j u)) ∧
      ∀ u : space n, M.length u = dist (Path.iso u w (point k u)) (point j u) := by
  obtain ⟨l,h,hsep,_,hh⟩ := hc.reduce_moving
  obtain ⟨v,he',hr,hp⟩ := h.pass_moving H hsep (by rw [hh,he])
  have hg : unfolded k v 0 = Path.iso 0 w (point k 0) := by
    rw [moved_endpoint,← Path.iso_move,he',hh]
  have hd : dist (unfolded k v 0) (point j 0) = t := by rw [hg,dist_comm,he]
  have hn := dist_pos.mp (hd.symm ▸ ht : 0 < dist (unfolded k v 0) (point j 0))
  let M : Leg n := ⟨j,k,v,hn⟩
  have hl (u : space n) : Path.iso u v.reverse (point j u) =
      Path.iso u w.reverse (point j u) := (hr u).trans (reverse_eq (hh u) _)
  refine ⟨M,rfl,rfl,?_,hg,fun u => ?_,fun u => ?_⟩
  · by_cases hm : M.word = []
    · exact .inl hm
    refine .inr ((test H M).mpr ⟨?_,fun h => (hm h).elim⟩)
    rw [velocity,moved_endpoint,←Path.iso_move]
    exact hp
  · rw [moved_endpoint,← Path.iso_move]
    exact hl u
  · change ‖unfolded k v u - point j u‖ = _
    rw [moved_endpoint,← Path.iso_move,dist_eq_norm,← reverse_length,← reverse_length u w,hl]

end Polygon.Transfer.Shear.Billiard.Contacts
