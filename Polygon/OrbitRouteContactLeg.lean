import Polygon.OrbitRouteContactPass
import Polygon.OrbitRouteChains

/-! # A tight contact record between vertices represents an actual physical leg

Initial gliding along an incident side can be stripped from the
unfolding without changing the endpoint. Every subsequent reflection
passes the strict geometric test. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Contacts
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i j k : Fin n}
    {p a q : Plane} {w : List (Fin n)} {s t : ℝ}

lemma remove_glide (H : Arena z K) (hp : p ∈ K.pts.extremePoints ℝ)
    (hq : q ∈ K.pts.extremePoints ℝ) (hi : face z i p = 1)
    (ha : a ∈ edge z i) (hs : dist p a ≤ s) (hc : Contacts z a q w t)
    (he : dist p (Path.iso z (i::w) q) = s+t) :
    Path.iso z w q = Path.iso z (i::w) q := by
  have hf : reflectSide i z p = p := by
    rcases H.active hp.1 hi with h|h|h
    · rw [h];simp [reflectSide]
    · rw [h];exact Core.fixed_end i z
    · exact reflect_fixed h
  have hp' : p ≠ a := fun h => Set.disjoint_left.mp (H.no_vertex i) ha (h ▸ hp)
  let v := Path.iso z (i::w) q - p
  have hv : Path.iso z (i::w) q = line p v 1 := by simp [v,line]
  obtain ⟨r,hr,hh⟩ := contact_time H hq hp' ha hs hc he hv one_pos
  have ht := reflect_line i z p v r
  rw [hf,hh,reflect_fixed ha,←hh,line,line] at ht
  have hh' := smul_right_injective Plane hr.1.ne' (add_left_cancel ht)
  have hfix := reflect_line i z p v 1
  rw [hf,←hh',←hv] at hfix
  exact (bounce_twice _ _ _).symm.trans hfix

theorem to_pass (H : Arena z K) (hp : p ∈ K.pts.extremePoints ℝ)
    (hq : q ∈ K.pts.extremePoints ℝ)
    (hc : Contacts z p q w t) (hsep : Separate w) (he : dist p (Path.iso z w q) = t) :
    ∃ l : List (Fin n), l.length ≤ w.length ∧ Path.iso z l q = Path.iso z w q ∧
      Pass z p (Path.iso z l q-p) l := by
  induction w generalizing t with
  | nil => exact ⟨[],le_rfl,rfl,trivial⟩
  | cons i w ih =>
    rcases ((H.inside _).mp hp.1 i).eq_or_lt with hi|hi
    · cases hc with
      | @hit _ a _ _ _ s t ha hs h =>
        have hg := remove_glide H hp hq hi ha hs h he
        obtain ⟨l,hl,he',hpass⟩ := ih (h.prepend hs) hsep.tail (by rw [hg,he])
        exact ⟨l,by simp only [List.length_cons];omega,he'.trans hg,hpass⟩
    refine ⟨_,le_rfl,rfl,hc.pass H hq hsep ?_ he ?_ one_pos⟩
    · intro j l h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact hi
    · simp [line]

theorem physical (H : Arena (0:space n) K)
    (hc : Contacts 0 (point j 0) (point k 0) w t)
    (he : dist (point j 0) (Path.iso 0 w (point k 0)) = t) (ht : 0 < t) :
    ∃ M : Leg n, M.start = j ∧ M.finish = k ∧ M.word.length ≤ w.length ∧
      unfolded k M.word 0 = Path.iso 0 w (point k 0) ∧ M.length 0 = t ∧ PhysicalLeg K M 0 := by
  obtain ⟨l,h,hsep,hl,hh⟩ := hc.reduce
  obtain ⟨v,hv,he',hp⟩ := h.to_pass H (H.vertex j) (H.vertex k) hsep (by rw [hh,he])
  have hg : unfolded k v 0 = Path.iso 0 w (point k 0) := by
    rw [moved_endpoint,← Path.iso_move,he',hh]
  have hd : dist (unfolded k v 0) (point j 0) = t := by rw [hg,dist_comm,he]
  have hn := dist_pos.mp (hd.symm ▸ ht : 0 < dist (unfolded k v 0) (point j 0))
  let M : Leg n := ⟨j,k,v,hn⟩
  refine ⟨M,rfl,rfl,hv.trans hl,hg,by rw [Leg.length,←dist_eq_norm];exact hd,?_⟩
  by_cases hm : M.word = []
  · exact .inl hm
  refine .inr ((test H M).mpr ⟨?_,fun h => (hm h).elim⟩)
  rw [velocity,moved_endpoint,←Path.iso_move]
  exact hp

end Polygon.Transfer.Shear.Billiard.Contacts
