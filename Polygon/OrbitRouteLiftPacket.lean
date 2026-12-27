import Polygon.OrbitRoutePacketLaunch

/-! # A physical launch after at most one initial change of sheet -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Set Real OrbitMark Transfer.Ray Metric
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p q x y ξ v : Plane} {i j : Fin n} {r a B t : ℝ} {c w : List (Fin n)}

structure Lift (z : space n) (K : Body) (x ξ : Plane)
    (c : List (Fin n)) (p v : Plane) : Prop where
  length : c.length ≤ 1
  direction : ‖v‖ = 1
  start : Departure z K p v
  line_eq : ∀ s, Path.iso z c (line p v s) = line x (unitDir ξ) s

lemma Lift.direct (he : Departure z K x (unitDir ξ)) (hn : ξ ≠ 0) :
    Lift z K x ξ [] x (unitDir ξ) :=
  ⟨by simp,unit_norm hn,he,fun _ => rfl⟩

lemma Lift.mirror (he : Departure z K (reflectSide j z x) (reflect z j (unitDir ξ)))
    (hn : ξ ≠ 0) :
    Lift z K x ξ [j] (reflectSide j z x) (reflect z j (unitDir ξ)) := by
  refine ⟨by simp,by rw [mirror_speed,unit_norm hn],he,?_⟩
  intro s
  change reflectSide j z (line (reflectSide j z x) (reflect z j (unitDir ξ)) s) = _
  rw [← reflect_line]
  exact bounce_twice _ _ _

lemma directed_edge (H : Arena z K) (he : x ∈ edge z j) (hv : face z j v < 0) :
    Departure z K x v := by
  refine ⟨H.member he,fun k => ?_⟩
  rcases eq_or_ne j k with rfl|hne
  · exact .inr hv
  exact .inl (H.hit_strict hne he)

theorem Packet.lift (Q : Packet z i B r a x ξ) (H : NearTable z K) (hB : 0 ≤ B)
    (hp : p ∈ K.pts) (hx : dist p x < min r 1 * a/64) :
    ∃ c u v, Lift z K x ξ c u v := by
  have hr := Q.radius
  have ha := Q.width.1
  have hm : 0 < min r 1 * a/64 := by positivity
  have hu : 2*(min r 1 * a/64) ≤ 3/4 := by
    linarith [mul_le_mul_of_nonneg_right (min_le_right r 1) ha.le,Q.width.2]
  have hv (j : Fin n) : 3*(min r 1 * a/64) ≤ dist x (point j z) := by
    have hh := Q.first_clearance hB le_rfl j
    rw [line,zero_smul,add_zero,add_zero] at hh
    linarith [mul_le_mul_of_nonneg_right (min_le_left r 1) ha.le]
  rcases H.flat_disk hp (mem_ball.mpr hx) hu hv with h|⟨j,q,hq,_,h⟩
  · exact ⟨[],_,_,Lift.direct (H.depart_interior (h (mem_ball_self hm)) _) Q.nonzero⟩
  obtain ⟨hc,hi,_,hr',hf⟩ := h x (mem_ball_self hm)
  rcases lt_trichotomy (face z j x) 1 with hlt|he|hgt
  · exact ⟨[],_,_,Lift.direct (H.depart_interior (hi.mpr hlt) _) Q.nonzero⟩
  · obtain ⟨hj,hfix⟩ := hf ⟨subset_closure (hc.mpr he.le),fun h => he.not_lt (hi.mp h)⟩
    rcases lt_or_gt_of_ne (Q.transverse H.toArena hB hj) with hlt|hgt
    · exact ⟨[],_,_,Lift.direct (directed_edge H.toArena hj hlt) Q.nonzero⟩
    refine ⟨[j],_,_,Lift.mirror ?_ Q.nonzero⟩
    rw [hfix]
    exact directed_edge H.toArena hj (by rw [H.reflect_face];exact neg_neg_of_pos hgt)
  exact ⟨[j],_,_,Lift.mirror (H.depart_interior (hr'.mpr hgt) _) Q.nonzero⟩

namespace Lift
variable {u : Plane} (J : Lift z K x ξ c p v) (h : Sweep z K p v t w y u)

include J h

lemma path (s : ℝ) : Path.iso z (c++w) (line y u s) = line x (unitDir ξ) (t+s) := by
  rw [Path.iso_append]
  change Path.iso z c (Path.iso z w (line y u s)) = _
  rw [h.unfold_line,J.line_eq]

lemma endpoint : Path.iso z (c++w) y = line x (unitDir ξ) t := by
  simpa only [line,zero_smul,add_zero] using J.path h 0

lemma velocity : (Path.iso z (c++w)).toRealLinearIsometryEquiv u = unitDir ξ := by
  have he := linear_transport (Path.iso z (c++w)) (line y u 1) y
  rw [J.path h,J.endpoint h,line,one_smul,add_sub_cancel_left] at he
  rw [he,line,line]
  module

lemma developed_tip (H : NearTable z K) (ht : t ≤ B)
    {e : List (Fin n)} (he : e.length ≤ 1) (i j : Fin n) :
    Path.iso z ((c++w)++e) (point j z) - point i z ∈ tips z i B := by
  have hh := h.run
  rw [J.direction,mul_one] at hh
  exact run_tip H hh ht (by simp only [List.length_append];have := J.length;omega) i j

end Lift
end Polygon.Transfer.Shear.Billiard.Angular
