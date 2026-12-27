import Polygon.OrbitShearRecutSegment

/-! # Reading the first open flight at an arbitrary interior or boundary cut -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Transfer.Ray OrbitMark Set
variable {n : ℕ} [NeZero n] {K : Body} {p q v : Plane} {t s : ℝ} {w : List (Fin n)}

lemma maximal (H : Arena (0 : space n) K)
    (hf : Flight K p v t) (hs : line p v s ∈ K.pts) : s ≤ t := by
  have hp : line p v t ∈ K.pts := K.compact.isClosed.closure_eq ▸ hf.ends.1
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ face (0 : space n) i (line p v t) := by
    by_contra! h
    exact hf.ends.2 ((H.strict _).mpr h)
  have he := ((H.inside _).mp hp i).antisymm hi
  have hm := (H.strict _).mp (hf.inside _ ⟨half_pos hf.pos,half_lt_self hf.pos⟩) i
  have hr := (H.inside _).mp hs i
  rw [line,map_add,map_smul,smul_eq_mul] at hm he hr
  have hv : 0 < face 0 i v := pos_of_mul_pos_right
    (by linarith : 0 < t*face 0 i v) hf.pos.le
  exact le_of_mul_le_mul_right (by linarith : s * face 0 i v ≤ t * face 0 i v) hv

lemma drop_flight (hf : Flight K p v t) (hs : 0 < s) (ht : s < t) :
    Flight K (line p v s) v (t-s) := by
  refine ⟨sub_pos.mpr ht,?_,by rw [shift_time];exact hf.ends⟩
  intro r hr
  rw [show r = r+s-s by ring,shift_time]
  exact hf.inside _ ⟨add_pos hr.1 hs,by linarith [hr.2]⟩

/-- What is left at the cut. The child velocity has already been
reflected when the cut lies on a physical edge. -/
inductive Remainder (n : ℕ) [NeZero n] (K : Body) (q p v : Plane) : ℝ → Prop
  | done (he : p = q) : Remainder n K q p v 0
  | inside {t : ℝ} {w : List (Fin n)} (hi : p ∈ interior K.pts)
      (h : Trip 0 K q p v t w) : Remainder n K q p v t
  | wall {i : Fin n} {t : ℝ} {w : List (Fin n)} (hi : p ∈ Billiard.edge 0 i)
      (h : Trip 0 K q p (reflect 0 i v) t w) : Remainder n K q p v t

lemma Trip.advance (H : Arena (0 : space n) K) (h : Trip (0 : space n) K q p v t w)
    (hs : 0 < s) (hm : line p v s ∈ K.pts) :
    Remainder n K q (line p v s) v (t-s) := by
  cases h with
  | @stop _ _ t hf he hq =>
    rcases (maximal H hf hm).eq_or_lt with rfl|ht
    · rw [sub_self]
      exact .done he
    exact .inside (w := []) (hf.inside _ ⟨hs,ht⟩)
      (.stop (drop_flight hf hs ht) (by rwa [shift_time]) hq)
  | @step _ _ t a i l hf he hh =>
    rcases (maximal H hf hm).eq_or_lt with rfl|ht
    · exact .wall he hh
    refine .inside (w := i::l) (hf.inside _ ⟨hs,ht⟩) (.step (drop_flight hf hs ht)
      (by rwa [shift_time]) ?_)
    rwa [shift_time,sub_sub_sub_cancel_right]

lemma Trip.hit_shrinks (H : Arena (0 : space n) K) {i : Fin n}
    (h : Trip (0 : space n) K q p v t w) (hs : 0 < s)
    (he : line p v s ∈ Billiard.edge 0 i) :
    ∃ l : List (Fin n), l.length < w.length ∧
      Trip 0 K q (line p v s) (reflect 0 i v) (t-s) l := by
  have ht {p v : Plane} {t : ℝ} (hf : Flight K p v t)
      (he : line p v s ∈ Billiard.edge 0 i) : s = t :=
    (maximal H hf (H.member he)).eq_of_not_lt
      (fun hh => (H.edge_mem he).2 (hf.inside _ ⟨hs,hh⟩))
  cases h with
  | stop hf hq hv =>
    rw [ht hf he,hq] at he
    exact ((Set.disjoint_left.mp (H.no_vertex i)) he hv).elim
  | @step _ _ _ a k l hf hk hh =>
    have ha := ht hf he
    rw [ha] at he ⊢
    have hi : i = k := H.table.unique he hk
    subst i
    exact ⟨l,by simp,hh⟩

end Polygon.Transfer.Shear.Billiard

