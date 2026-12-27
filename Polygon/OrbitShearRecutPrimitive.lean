import Polygon.OrbitShearRecutSingle

/-! Arbitrary signed winding is allowed in the one-strip case. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real
variable {n : ℕ} {x y : ℝ}

lemma add_circumference (hn : 5 ≤ n) {j : ℕ} (h : (canonical hn).has (width n j) y)
    (k : ℤ) : (canonical hn).has (width n j) (y + k * circumference n j) := by
  rw [cylinder]
  cases k with
  | ofNat k =>
    simpa [mul_assoc] using Atlas.twists (canonical_reflects hn) h k
  | negSucc k =>
    convert Atlas.undo_twists h (k+1) using 1
    push_cast
    ring

lemma vertex_crossing (hn : 5 ≤ n) {C : Cell n}
    (hi : C.begins) (he : C.ends)
    (hc : C.crosses (width n C.j) y) : (canonical hn).has (width n C.j) y := by
  obtain ⟨k,hk⟩ := hc
  rw [mul_comm y] at hk
  have hy := mul_left_cancel₀ C.width_pos.ne' hk
  obtain ⟨a,ha⟩ := Cell.origin_vertex hi
  obtain ⟨b,hb⟩ := Cell.dest_vertex he
  have hh := canonical_side hn C.j
  have hd := canonical_diagonal hn C.valid
  have hr : (canonical hn).Reflects := canonical_reflects hn
  rw [hy]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb]
  · convert add_circumference hn hh (b-a+k) using 1
    push_cast
    ring
  · convert add_circumference hn (Atlas.flip_y hn hr hd) (b-a+k) using 1
    push_cast
    ring
  · convert add_circumference hn hd (b-a+k) using 1
    push_cast
    ring
  · convert add_circumference hn (Atlas.flip_y hn hr hh) (b-a+k) using 1
    push_cast
    ring

theorem Itinerary.casts.primitive (hn : 5 ≤ n) {P : Itinerary n}
    (h : P.casts x y) (hp : P.more = []) : (canonical hn).has x y := by
  have hx : x = width n P.first.j := by simpa only [hp,List.map_nil,List.sum_nil,add_zero] using h.1
  have he := P.terminal
  have hv : P.first.ends := by simpa [hp] using he
  subst x
  exact vertex_crossing hn P.initial hv (h.2 _ (List.mem_cons_self ..))

end Polygon.Transfer.Shear.Axis.Strips

