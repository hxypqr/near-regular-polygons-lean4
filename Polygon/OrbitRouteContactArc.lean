import Polygon.OrbitRouteContactLeg
import Polygon.OrbitRouteArc

/-! # A stationary path with contacts folds to a single physical leg

Interior and open-side sampling points can both be eliminated.
This conclusion applies also to a route tangent to a seam. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark Transfer.Ray Angular
variable {n k m : ℕ} [NeZero n] {z : space n} {K : Body}
    {a b p q x y : Plane} {s t : ℝ}

lemma CriticalAt.contact (h : CriticalAt K (broken a b) p)
    (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (ha : p ≠ a) (hb : p ≠ b) (hp : p ∈ K.pts) (hne : ∀ j, p ≠ point j z) :
    ∃ w : List (Fin n), Contacts z p p w 0 ∧ w.length ≤ 1 ∧
      Straight z w p (unitDir (p-a)) p (unitDir (b-p)) 0 := by
  rcases h.continuation H G ha hb hp hne with ht|⟨i,hi,ht⟩
  · refine ⟨[],.straight (by simp),by simp,?_⟩
    intro r
    rw [zero_add,ht]
    rfl
  have hw : Contacts z p p [i] 0 := by
    simpa using Contacts.hit hi (le_of_eq (dist_self p))
      (Contacts.straight (z:=z) (le_of_eq (dist_self p)))
  refine ⟨[i],hw,by simp,?_⟩
  intro r
  rw [zero_add,ht]
  change reflectSide i z (line p (unitDir (b-p)) r) = _
  rw [reflect_line,reflect_fixed hi]

inductive ContactArc (z : space n) (K : Body) :
    Plane → Plane → Plane → Plane → ℕ → ℝ → Prop
  | direct (p q : Plane) (w : List (Fin n)) (hw : w.length ≤ 2)
      (hl : 0 < dist (Path.iso z w q) p) (hc : Contacts z p q w (dist (Path.iso z w q) p)) :
      ContactArc z K p (Path.iso z w q) (Path.iso z w.reverse p) q
        1 (dist (Path.iso z w q) p)
  | join {p q a b x y r : Plane} {k m : ℕ} {s t : ℝ}
      (left : ContactArc z K p x a r k s) (right : ContactArc z K r b y q m t)
      (hr : r ∈ K.pts) (hne : ∀ i, r ≠ point i z)
      (critical : CriticalAt K (broken a b) r) :
      ContactArc z K p x y q (k+m) (s+t)

namespace ContactArc

lemma free (K : Body) (z : space n) (hp : p ≠ q) :
    ContactArc z K p q p q 1 (dist q p) :=
  .direct p q [] (by simp) (dist_pos.mpr hp.symm) (.straight (dist_comm ..).le)

theorem forget (h : ContactArc z K p x y q m t) :
    StationaryArc z K p x y q m t := by
  induction h with
  | direct p q w hw hl _ => exact .direct p q w hw hl
  | join _ _ hr hne hc ih ih' => exact ih.join ih' hr hne hc

theorem develop (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (h : ContactArc z K p x y q m t) :
    ∃ w : List (Fin n), w.length + 1 ≤ 3*m ∧ Contacts z p q w t ∧
      Straight z w p (unitDir (x-p)) q (unitDir (q-y)) t := by
  induction h with
  | direct p q w hw _ hc => exact ⟨w,by omega,hc,Straight.segment z w p q⟩
  | join left right hr hne critical ih ih' =>
    obtain ⟨w,hw,h,hs⟩ := ih
    obtain ⟨w',hw',h',hs'⟩ := ih'
    obtain ⟨l,hl,hn,hc⟩ := critical.contact H G left.forget.data.2.2 right.forget.data.2.1 hr hne
    refine ⟨w ++ l ++ w',?_,?_,?_⟩
    · simp only [List.length_append]
      omega
    · simpa only [add_zero] using (h.append hl).append h'
    · simpa only [add_zero] using (hs.concat hc).concat hs'

theorem physical (H : Arena (0 : space n) K) (G : Tail.Fan.NormalData K (0 : space n))
    {i j : Fin n} (h : ContactArc (0 : space n) K (point i 0) x y (point j 0) m t) :
    ∃ M : Leg n, M.start = i ∧ M.finish = j ∧ M.word.length + 1 ≤ 3*m ∧
      M.length 0 = t ∧ PhysicalLeg K M 0 ∧
      unfolded j M.word 0 = point i 0 + t • unitDir (x-point i 0) := by
  obtain ⟨w,hw,hc,hs⟩ := h.develop H G
  have hd := h.forget.data
  have he := hs.length hd.1.le (unit_norm (sub_ne_zero.mpr hd.2.1.symm))
  obtain ⟨M,hi,hj,hl,hh,ht,hm⟩ := hc.physical H ((dist_comm ..).trans he) hd.1
  exact ⟨M,hi,hj,by omega,ht,hm,hh.trans hs.endpoint⟩

end ContactArc
end Polygon.Transfer.Shear.Billiard
