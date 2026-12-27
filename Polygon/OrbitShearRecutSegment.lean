import Polygon.OrbitShearRecutDescent

/-! # Concatenation of physical pieces cut by interior and edge lines

The end of a section can be interior to the polygon. In that case
the adjacent free flights have to be merged. A cut through an actual
open edge instead creates a reflection. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Transfer.Ray Set OrbitMark
variable {n : ℕ} [NeZero n] {K : Body} {p q v w z : Plane} {t s : ℝ} {l : List (Fin n)}

def Free (K : Body) (p v : Plane) (t : ℝ) :=
  0 < t ∧ ∀ r ∈ Ioo (0:ℝ) t, line p v r ∈ interior K.pts

lemma shift_time (p v : Plane) (s t : ℝ) :
    line (line p v t) v (s-t) = line p v s := by
  unfold line
  module

omit [NeZero n] in
lemma Free.merge (h : Free K p v t) (hi : line p v t ∈ interior K.pts)
    (hs : Flight K (line p v t) v s) : Flight K p v (t+s) := by
  refine ⟨add_pos h.1 hs.pos,?_,?_⟩
  · intro r hr
    rcases lt_trichotomy r t with hr'|rfl|hr'
    · exact h.2 r ⟨hr.1,hr'⟩
    · exact hi
    · rw [← shift_time p v r t]
      exact hs.inside _ ⟨sub_pos.mpr hr',by linarith [hr.2]⟩
  · rw [← shift_time p v (t+s) t,add_sub_cancel_left]
    exact hs.ends

lemma Trip.prepend (ht : Trip (0 : space n) K q (line p v t) v s l)
    (h : Free K p v t) (hi : line p v t ∈ interior K.pts) :
    Trip (0 : space n) K q p v (t+s) l := by
  cases ht with
  | stop hf he hv =>
    apply Trip.stop (h.merge hi hf) _ hv
    rwa [← shift_time p v _ t,add_sub_cancel_left]
  | @step _ _ s a i l hf he ht =>
    apply Trip.step (h.merge hi hf)
    · rwa [← shift_time p v _ t,add_sub_cancel_left]
    · rwa [← shift_time p v _ t,add_sub_cancel_left,add_sub_add_left_eq_sub]

/-- One straight stretch to an interior cut or to an actual open side. -/
inductive Stretch (n : ℕ) [NeZero n] (K : Body) (p v : Plane) (t : ℝ) : Plane → Plane → Prop
  | through (h : Free K p v t) (hi : line p v t ∈ interior K.pts) :
      Stretch n K p v t (line p v t) v
  | bounce (i : Fin n) (h : Free K p v t) (hi : line p v t ∈ edge 0 i) :
      Stretch n K p v t (line p v t) (reflect 0 i v)

lemma Stretch.prepend (H : Arena (0 : space n) K) (h : Stretch n K p v t q w)
    (ht : Trip (0 : space n) K z q w s l) : ∃ l', Trip (0 : space n) K z p v (t+s) l' := by
  cases h with
  | through hf hi => exact ⟨_,ht.prepend hf hi⟩
  | bounce i hf hi =>
    exact ⟨i :: l,.step ⟨hf.1,hf.2,H.edge_mem hi⟩ hi (by rwa [add_sub_cancel_left])⟩

lemma Trip.endpoint (h : Trip (0 : space n) K q p v t l) :
    move 0 l q = line p v t := by
  induction h with
  | stop _ he _ => exact he.symm
  | step _ he _ ih =>
    rw [move,Function.comp_apply,ih,← reflect_shift _ he]
    exact bounce_twice _ _ _

lemma physical_of_trip {i j : Fin n} (hv : v ≠ 0)
    (h : Trip 0 K (point j 0) (point i 0) v 1 l) :
    ∃ L : Leg n, L.start = i ∧ outgoing L = v ∧ Trajectory K L 0 := by
  have he : unfolded j l 0 = point i 0 + v := by
    rw [moved_endpoint,h.endpoint,line,one_smul]
  have hne : unfolded j l 0 ≠ point i 0 := by rw [he];simpa using hv
  let L : Leg n := ⟨i,j,l,hne⟩
  have hm : velocity L 0 = v := by
    change unfolded j l 0 - _ = _
    rw [he]
    exact add_sub_cancel_left _ _
  refine ⟨L,rfl,hm,?_⟩
  rw [Trajectory,hm]
  exact h

end Polygon.Transfer.Shear.Billiard

