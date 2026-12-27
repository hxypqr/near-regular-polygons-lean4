import Polygon.OrbitRouteBetween
import Polygon.OrbitSpatialWeightedDirection
import Polygon.OrbitRouteInteriorWall

/-! # A varying length adjacent to a tip has positive outward radial derivative -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice
open scoped ContDiff
variable {k : ℕ}

open Angular
namespace CornerPlan
variable {e : Fin (k+1) → Fin N} {T : Fin (k+1) → ℝ}
    {X : Fin (k+1) → Plane} {F : CornerPlan e T X} {i : Fin (k+1)}


lemma Located.ne_before (h : F.Located K) (i : Fin (k+1)) : X i ≠ F.before i := by
  by_cases ht : i ∈ F.cuts
  · rw [before,if_pos ht]
    exact h.off i _
  exact (h.link i ht).forget.data.2.2

lemma Located.ne_after (h : F.Located K) (i : Fin (k+1)) : X i ≠ F.after i := by
  by_cases ht : i+1 ∈ F.cuts
  · rw [after,if_pos ht]
    exact h.off i _
  exact (h.step F i ht).forget.data.2.1

lemma radial_dot {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u+v ≠ 0) :
    0 < inner ℝ (u+v) u ∧ 0 < inner ℝ (u+v) v := by
  have hp : 0 < inner ℝ (u+v) (u+v) := real_inner_self_pos.mpr hne
  have he : inner ℝ (u+v) u = inner ℝ (u+v) v := by
    rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm v u,hu,hv,add_comm]
  rw [inner_add_right,he] at hp
  rw [he]
  constructor <;> linarith

def radialSlope (F : CornerPlan e T X) (i : Fin (k+1)) (y : Plane) :=
  deriv (fun u : ℝ => broken (F.before i) (F.after i)
    (X i + u • unitDir (X i - y))) 0

theorem Located.radial_pos (h : F.Located K) {d : Plane}
    (hd : deriv (fun u : ℝ => broken (F.before i) (F.after i) (X i + u • d)) 0 ≠ 0) :
    0 < F.radialSlope i (F.before i) ∧ 0 < F.radialSlope i (F.after i) := by
  have ha := h.ne_before i
  have hb := h.ne_after i
  have he (v : Plane) :
      deriv (fun u : ℝ => broken (F.before i) (F.after i) (X i + u • v)) 0 =
        inner ℝ (unitDir (X i - F.before i) + unitDir (X i - F.after i)) v := by
    rw [inner_add_left]
    exact ((dist_first ha v).add (dist_first hb v)).deriv
  unfold radialSlope
  rw [he,he]
  apply radial_dot (Angular.unit_norm (sub_ne_zero.mpr ha)) (Angular.unit_norm (sub_ne_zero.mpr hb))
  exact fun hz => hd (by rw [he,hz,inner_zero_left])

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
