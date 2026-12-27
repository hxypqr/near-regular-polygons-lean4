import Polygon.OrbitRouteLines
import Polygon.OrbitRouteCases

/-! # Stationary concatenations of short-time images

The two inner points of an arc record the source and target in the
charts of its last and first sample, respectively. The two endpoint
velocities are preserved by concatenation. A chain of m short-time
images develops to one word of length at most 3m-1, irrespective of
how many of the intermediate samples lie on seams. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark Transfer.Ray Angular NormalForm.Sectors
variable {n k m : ℕ} [NeZero n] {z : space n} {K : Body}
    {a b p q x y : Plane} {s t : ℝ}

inductive StationaryArc (z : space n) (K : Body) :
    Plane → Plane → Plane → Plane → ℕ → ℝ → Prop
  | direct (p q : Plane) (w : List (Fin n)) (hw : w.length ≤ 2)
      (hl : 0 < dist (Path.iso z w q) p) :
      StationaryArc z K p (Path.iso z w q) (Path.iso z w.reverse p) q
        1 (dist (Path.iso z w q) p)
  | join {p q a b x y r : Plane} {k m : ℕ} {s t : ℝ}
      (left : StationaryArc z K p x a r k s) (right : StationaryArc z K r b y q m t)
      (hr : r ∈ K.pts) (hne : ∀ i, r ≠ point i z)
      (critical : CriticalAt K (broken a b) r) :
      StationaryArc z K p x y q (k+m) (s+t)

namespace StationaryArc

theorem wall {i : Fin n} (K : Body) (h : wallTime z i p q t) (ht : 0 < t) :
    ∃ x y : Plane, StationaryArc z K p x y q 1 t := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨_,_,.direct p q w ?_ ht⟩
  simp only [wallWords,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> simp

theorem data (h : StationaryArc z K p x y q m t) :
    0 < t ∧ p ≠ x ∧ q ≠ y := by
  induction h with
  | direct p q w hw hl =>
    refine ⟨hl,(dist_pos.mp hl).symm,?_⟩
    rw [dist_eq_norm] at hl
    exact sub_ne_zero.mp (norm_pos_iff.mp ((reverse_length z w p q).symm ▸ hl))
  | join _ _ _ _ _ ih ih' => exact ⟨add_pos ih.1 ih'.1,ih.2.1,ih'.2.2⟩

theorem developed (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (h : StationaryArc z K p x y q m t) :
    ∃ w : List (Fin n), w.length + 1 ≤ 3*m ∧
      Straight z w p (unitDir (x-p)) q (unitDir (q-y)) t := by
  induction h with
  | direct p q w hw _ => exact ⟨w,by omega,Straight.segment z w p q⟩
  | join left right hr hne critical ih ih' =>
    obtain ⟨w,hw,hs⟩ := ih
    obtain ⟨w',hw',hs'⟩ := ih'
    obtain ⟨l,hl,hc⟩ := critical.seam H G left.data.2.2 right.data.2.1 hr hne
    refine ⟨w ++ l ++ w',?_,?_⟩
    · simp only [List.length_append]
      omega
    · simpa only [add_zero] using (hs.concat hc).concat hs'

theorem distance (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (h : StationaryArc z K p x y q m t) :
    ∃ w : List (Fin n), w.length + 1 ≤ 3*m ∧ dist (Path.iso z w q) p = t := by
  obtain ⟨w,hw,hs⟩ := h.developed H G
  exact ⟨w,hw,hs.length h.data.1.le (unit_norm (sub_ne_zero.mpr h.data.2.1.symm))⟩

theorem loop (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (h : StationaryArc z K p x y p m t)
    (hp : p ∈ K.pts) (hne : ∀ i, p ≠ point i z)
    (hc : CriticalAt K (broken y x) p) :
    ∃ w : List (Fin n), w.length ≤ 3*m ∧ doubled w z = t := by
  obtain ⟨w,hw,hs⟩ := h.developed H G
  obtain ⟨l,hl,he⟩ := hc.seam H G h.data.2.2 h.data.2.1 hp hne
  have ht := hs.concat he
  rw [add_zero] at ht
  have hu := ht.length h.data.1.le (unit_norm (sub_ne_zero.mpr h.data.2.1.symm))
  refine ⟨w ++ l,by rw [List.length_append];omega,?_⟩
  have hd := dist_pos.mp (hu.symm ▸ h.data.1 : 0 < dist (Path.iso z (w ++ l) p) p)
  refine (closed_length hd ?_).trans hu
  rw [ht.endpoint,ht t]
  unfold line
  module

end StationaryArc
end Polygon.Transfer.Shear.Billiard
