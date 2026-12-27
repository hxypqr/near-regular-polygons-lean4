import Polygon.OrbitRouteOneWall

/-! # A flat or reflected chart on the entire moving packet disk -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray Metric
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p q x y : Plane} {i : Fin n} {r : ℝ}

lemma arena_mirror_dist (hp : p ∈ edge z i) (q : Plane) :
    dist (reflectSide i z q) p = dist q p := by
  have hs : dist (reflectSide i z q) (reflectSide i z p) = dist q p := bounce_dist _ _ _ _
  rwa [reflect_fixed hp] at hs

lemma Arena.mirror_face (H : Arena z K) (hp : p ∈ edge z i) (q : Plane) :
    face z i (reflectSide i z q) = 2 - face z i q := by
  have hs := H.reflect_face i (q-p)
  have hh := reflect_line i z p (q-p) 1
  simp only [line,one_smul,add_sub_cancel,reflect_fixed hp] at hh
  rw [hh,map_add,H.hit_eq hp,hs,map_sub,H.hit_eq hp]
  linarith

def FlatDisk (z : space n) (K : Body) (x : Plane) (r : ℝ) : Prop :=
  ball x r ⊆ interior K.pts ∨
    ∃ (i : Fin n) (p : Plane), p ∈ edge z i ∧ p ∈ ball x r ∧
      ∀ y ∈ ball x r,
        (y ∈ K.pts ↔ face z i y ≤ 1) ∧
        (y ∈ interior K.pts ↔ face z i y < 1) ∧
        (reflectSide i z y ∈ K.pts ↔ 1 ≤ face z i y) ∧
        (reflectSide i z y ∈ interior K.pts ↔ 1 < face z i y) ∧
        (y ∈ frontier K.pts → y ∈ edge z i ∧ reflectSide i z y = y)

namespace NearTable
variable (H : NearTable z K)
include H

lemma disk_inside (hp : p ∈ K.pts) (hp' : p ∈ ball x r)
    (hf : ∀ y ∈ ball x r, y ∉ frontier K.pts) : ball x r ⊆ interior K.pts := by
  have hi : p ∈ interior K.pts := by
    by_contra he
    exact hf p hp' ⟨subset_closure hp,he⟩
  intro y hy
  by_cases he : y ∈ K.pts
  · by_contra hh
    exact hf y hy ⟨subset_closure he,hh⟩
  have hd := H.depart_interior hi (y-p)
  have he' : line p (y-p) 1 ∉ K.pts := by simpa [line] using he
  obtain ⟨s,hs,ht⟩ := H.first_exit hd zero_le_one he'
  have hl : line p (y-p) s ∈ ball x r := by
    rw [show line p (y-p) s = (1-s) • p+s • y by unfold line;module]
    exact convex_ball x r hp' hy (sub_nonneg.mpr hs.le) ht.pos.le (sub_add_cancel _ _)
  exact (hf _ hl ht.ends).elim

theorem flat_disk (hp : p ∈ K.pts) (hp' : p ∈ ball x r) (hr : 2*r ≤ 3/4)
    (hv : ∀ j, 3*r ≤ dist x (point j z)) : FlatDisk z K x r := by
  classical
  by_cases hf : ∀ y ∈ ball x r, y ∉ frontier K.pts
  · exact .inl (H.disk_inside hp hp' hf)
  push Not at hf
  obtain ⟨q,hq,hq'⟩ := hf
  have hh (u : Plane) (hu : u ∈ ball x r) (j : Fin n) : 2*r ≤ dist u (point j z) := by
    linarith [hv j,dist_triangle x u (point j z),dist_comm x u,mem_ball.mp hu]
  have hne (u : Plane) (hu : u ∈ ball x r) (j : Fin n) : u ≠ point j z := by
    have hr' := dist_nonneg.trans_lt (mem_ball.mp hu)
    exact dist_pos.mp ((by positivity : 0 < 2*r).trans_le (hh u hu j))
  obtain ⟨i,hi⟩ := H.frontier_side hq' (hne q hq)
  have had (v : Plane) (h : v ∈ ball q (2*r)) :
      v ∈ interior K.pts ↔ face z i v < 1 :=
    ⟨fun hv => (H.strict v).mp hv i,H.wall_entry hi hr (hh _ hq) h⟩
  refine .inr ⟨i,q,hi,hq,fun y hy => ?_⟩
  have hd : y ∈ ball q (2*r) :=
    mem_ball.mpr (by linarith [dist_triangle y x q,dist_comm q x,mem_ball.mp hy,mem_ball.mp hq])
  have hd' : reflectSide i z y ∈ ball q (2*r) := by
    rw [mem_ball,arena_mirror_dist hi]
    exact hd
  refine ⟨H.wall_closed hi hr (hh _ hq) hd,had y hd,?_,?_,?_⟩
  · rw [H.wall_closed hi hr (hh _ hq) hd',H.mirror_face hi]
    constructor <;> intro <;> linarith
  · rw [had _ hd',H.mirror_face hi]
    constructor <;> intro <;> linarith
  intro he
  obtain ⟨j,hj⟩ := H.frontier_side he (hne _ hy)
  have hs : dist q y < 2*r := by rw [dist_comm];exact hd
  have hji := H.only_edge hi hj (hs.trans_le hr) (fun k => hs.trans_le (hh q hq k))
  subst j
  exact ⟨hj,reflect_fixed hj⟩

end NearTable

namespace Angular.Packet
variable {a B t : ℝ} {w : List (Fin n)} {ξ u : Plane}

lemma flat (Q : Packet z i B r a x ξ) (H : NearTable z K)
    (hw : PhysicalSweep z K x (unitDir ξ) t w y u) (ht : t ≤ B) :
    FlatDisk z K y (min r 1*a/64) := by
  have hp := Q.radius
  have ha := Q.width.1
  have he := hw.sweep.nonnegative
  apply H.flat_disk hw.ends (mem_ball_self (by positivity))
  · have hh := mul_le_mul_of_nonneg_right (min_le_right r 1) ha.le
    linarith [Q.width.2]
  intro j
  refine le_trans ?_ (Q.clearance H hw.sweep ht j)
  have hh : min r 1 ≤ r+t := (min_le_left r 1).trans (le_add_of_nonneg_right he)
  linarith [mul_le_mul_of_nonneg_right hh ha.le,show 0 < min r 1 * a by positivity]

end Angular.Packet
end Polygon.Transfer.Shear.Billiard
