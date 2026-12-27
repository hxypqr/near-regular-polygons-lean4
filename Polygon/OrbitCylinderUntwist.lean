import Polygon.OrbitShearRayRecovery
import Polygon.OrbitCylinderLaunch

/-! # Recovering the initial vertex and direction from a short untwisted arm -/
noncomputable section
namespace Polygon.Transfer.Shear
open Axis Billiard OrbitMark Real DihedralGroup
variable {n : ℕ} [NeZero n] {A : Piece n → Prop}

lemma carry_vertex (i j : Fin n) (b : Bool) :
    ∃ g : DihedralGroup n, perm g i = j ∧ mirrorFlag g = b := by
  cases b
  · refine ⟨r (ZMod.finEquiv n (j-i)),?_,rfl⟩
    simp [perm,posIdx]
  · refine ⟨sr (ZMod.finEquiv n (-j-i)),?_,rfl⟩
    simp [perm,posIdx]

theorem Label.launch (hn : 5 ≤ n) (L : Label n A) {a : ℕ} (ha : 0 < a)
    (M : Leg n) {s : Bool} {b : Bool}
    (h : bearing M = complement n b (if s then arrival n L.chord (L.angleAt a)
      else departure n L.chord (L.angleAt a))) :
    ∃ g, Launch hn (L.leg a) M g s := by
  obtain ⟨g,hg,hb⟩ := carry_vertex (if s then (L.leg a).finish else (L.leg a).start) M.start b
  have hc := instance_copy hn (L.leg a) g s
  have hr := (L.fits _ ha).rays hn ha L.positive L.winding
  have ht := fit_range hn (shiftAngle_range hn ha L.positive L.chord) L.chord
  refine ⟨g,hc.start.trans hg,?_⟩
  change _ = bearing M
  rw [hc.start,(hc.rays hn).1,hr.1,hr.2,h]
  have hp : 0 < (L.leg a).length 0 := (L.root hn a).1
  cases s
  · simp only [Bool.false_eq_true,if_false]
    rw [relabel_angle hn _ ht.1 hp,hb]
    rfl
  · simp only [if_true]
    rw [relabel_angle hn _ ht.2 hp,hb]
    rfl

theorem Label.launch_of_shift (hn : 5 ≤ n) (L : Label n A) {a : ℕ} (ha : 0 < a)
    (M : Leg n) (hM : 0 ≤ bearing M) (hM' : bearing M ≤ wedge n) {u : ℝ}
    (he : u = initial n L.chord ∨ u = wedge n - initial n L.chord)
    (hs : |bearing M - u| = -L.angleAt a) :
    ∃ g s, Launch hn (L.leg a) M g s := by
  have ht : L.angleAt a < 0 := (shiftAngle_range hn ha L.positive L.chord).2
  have key (b s : Bool) (h : bearing M = complement n b (if s then
      arrival n L.chord (L.angleAt a) else departure n L.chord (L.angleAt a))) :
      ∃ g s, Launch hn (L.leg a) M g s := by
    obtain ⟨g,hg⟩ := L.launch hn ha M h
    exact ⟨g,s,hg⟩
  have hh := (abs_eq (by linarith : 0 ≤ -L.angleAt a)).mp hs
  cases hc : L.chord <;> simp [hc,initial,Twist.angle] at he
  · rcases he with he|he <;> rcases hh with hh|hh
    · apply key false false; simp [hc,complement,departure]; linarith
    · linarith
    · linarith
    · apply key false true; simp [hc,complement,arrival,initial]; linarith
  · rcases he with he|he <;> rcases hh with hh|hh
    · apply key true true; simp [hc,complement,arrival,initial,Twist.angle]; linarith
    · apply key false false; simp [hc,complement,departure]; linarith
    · apply key true false; simp [hc,complement,departure]; linarith
    · apply key false true; simp [hc,complement,arrival,initial,Twist.angle]; linarith

end Polygon.Transfer.Shear

