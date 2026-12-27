import Polygon.OrbitShearRecutCharts
import Polygon.OrbitShearRecutPass

/-! # From local chord charts to folded trajectories

The chart supplies only an initial position and velocity and the
endpoint tests for individual strips. The list of physical labels,
the total time, the unfolded endpoint identity and the conversion to a
trajectory with its angular framing are proved here. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real OrbitMark Billiard
variable {n : ℕ} [NeZero n] {K : Body} {x y : ℝ}

def Aligned (i : Fin n) (v : Plane) (x y : ℝ) : Prop :=
  x^2 + y^2 = ‖v‖^2 ∧ ∃ j : ℤ, y = inner ℝ (turn (j*(π/n)) (side i)) v

lemma Aligned.ne {i : Fin n} {v : Plane} (ha : Aligned i v x y) (hx : 0 < x) : v ≠ 0 := by
  intro hv
  have he := ha.1
  rw [hv,norm_zero] at he
  nlinarith [sq_pos_of_pos hx,sq_nonneg y]

lemma aligned_frame (hn : 5 ≤ n) (hK : Regular n K) {L : Leg n}
    (ht : Trajectory K L 0) (ha : Aligned L.start (outgoing L) x y) :
    Framed L x y := by
  obtain ⟨h, j, hj⟩ := ha
  let a := bearing L - j*(π/n)
  have hy : y = dy a (L.length 0) := by
    rw [hj,launch_vector hn hK ht,real_inner_smul_right,
      turn_dot _ _ (side_unit (by omega) _),show (j:ℝ)*(π/n)-bearing L = -a by unfold a;ring,cos_neg]
    rfl
  have hm := norm_components a (L.length 0)
  change x^2 + y^2 = (L.length 0)^2 at h
  rw [hy] at h
  have hx : x^2 = dx a (L.length 0)^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with he|he
  · exact ⟨j,a,.inl rfl,he,hy⟩
  · exact ⟨j,-a,.inr rfl,by simpa [dx] using he,by simpa [dy] using hy⟩

/-- Each test uses only one strip, and for a nonterminal strip the
next incoming section. There is no quantification over itineraries. -/
structure Local (n : ℕ) [NeZero n] (K : Body) (x y : ℝ) where
  state : Cell n → Plane → Plane → Prop
  initial : ∀ C : Cell n, C.begins → ¬ C.ends → C.simple (y/x) →
    ∃ (i : Fin n) (v : Plane), Aligned i v x y ∧ state C (point i 0) v
  step : ∀ {C D : Cell n} {p v : Plane}, C.follows D → C.simple (y/x) → D.simple (y/x) →
    state C p v → Passage n K p v (width n C.j / x) (Exit n K (state D))
  finish : ∀ {C : Cell n} {p v : Plane}, ¬ C.begins → C.ends → C.simple (y/x) →
    state C p v → Passage n K p v (width n C.j / x) (Terminal n)

lemma Local.run (H : Arena (0 : space n) K) (F : Local n K x y)
    (C : Cell n) (t : List (Cell n)) (hc : (C :: t).IsChain Cell.follows)
    (hh : ∀ D ∈ C :: t, D.simple (y/x)) (hf : ((C :: t).getLast (by simp)).ends)
    (hi : t = [] → ¬ C.begins) (p v : Plane) (hs : F.state C p v) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v
      ((width n C.j + (t.map (fun B => width n B.j)).sum)/x) l := by
  induction t generalizing C p v with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero]
    exact (F.finish (hi rfl) (by simpa using hf) (hh C (List.mem_cons_self ..)) hs).finish H
  | cons D t ih =>
    obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp hc
    have hv : ∀ B ∈ D :: t, B.simple (y/x) := fun B hB => hh _ (List.mem_cons_of_mem _ hB)
    have h₁ := F.step he (hh _ (List.mem_cons_self ..)) (hv _ (List.mem_cons_self ..)) hs
    rw [List.map_cons,List.sum_cons,add_div]
    apply h₁.prepend H
    intro q w hq
    exact ih D hc hv (by simpa using hf) (fun _ => he.strict.2) q w hq

def LocalCharts (n : ℕ) [NeZero n] (K : Body) : Prop :=
  ∀ x y : ℝ, 0 < x → |y| ≤ Twist.c n*x/2 → Nonempty (Local n K x y)

theorem LocalCharts.folds (hn : 5 ≤ n) (hK : Regular n K) (h : LocalCharts n K) :
    Folds n K := by
  intro P x y hp hx hy hs
  obtain ⟨F⟩ := h x y hx hy
  have he : ¬ P.first.ends :=
    (Itinerary.strict hp P.first (List.mem_cons_self ..)).resolve_left (not_not.mpr P.initial)
  obtain ⟨i,v,ha,hv⟩ := F.initial _ P.initial he (hs.2 _ (List.mem_cons_self ..))
  obtain ⟨j,l,ht⟩ := F.run (regular (by omega) hK) P.first P.more P.joins hs.2
    P.terminal (fun h => False.elim (hp h)) _ _ hv
  rw [← hs.1,div_self hx.ne'] at ht
  obtain ⟨L,hi,hv',hL⟩ := physical_of_trip (ha.ne hx) ht
  exact ⟨L,aligned_frame hn hK hL (by rw [hi,hv'];exact ha),hL⟩

theorem local_physical (hn : 5 ≤ n) (hK : Regular n K) (read : Reads n K)
    (fold : LocalCharts n K) {P : Piece n}
    (ht : ∀ L ∈ P.start :: P.rest, L.word = [] ∨ Trajectory K L 0) :
    (canonical hn).available P :=
  physical hn hK read (fold.folds hn hK) ht

end Polygon.Transfer.Shear.Axis.Strips

