import Polygon.OrbitSpatialDirectBeams
import Polygon.OrbitRouteInteriorWall

/-! # Two adjacent signed pulses agree, up to a unit factor, with the moving integral -/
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


variable {e : Fin (k+1) → Fin N} {T : Fin (k+1) → ℝ}
    {X : Fin (k+1) → Plane} {l : Fin (k+1) → Beam.Image}
    {i : Fin (k+1)} {d : ℝ}


def doublePulse (e : Fin (k+1) → Fin N) (T : Fin (k+1) → ℝ)
    (X : Fin (k+1) → Plane) (l : Fin (k+1) → Beam.Image) (i : Fin (k+1))
    (W V : Slab) (f : Plane → ℂ) (h : ℝ) (z : space N) (Y : Fin (k+1) → Plane)
    (p q t t' : ℝ) (y : Plane) :=
  f y * (Beam.sign (l i) *
    (beams e T X i).pulse (l i) W z (Y (previous i)) y h p t) *
    (Beam.sign (l (i+1)) *
    (beams e T X (i+1)).pulse (l (i+1)) V z y (Y (i+1)) h q t')

theorem norm_doublePulse (W V : Slab) (f : Plane → ℂ) (h : ℝ)
    (z : space N) (Y : Fin (k+1) → Plane) (p q t t' : ℝ) (U : Set Plane) :
    ‖∫ y in U, doublePulse e T X l i W V f h z Y p q t t' y‖ =
    ‖∫ y in U, timed W V f t t' h (routeFoci z (developments e l) Y i p q) y‖ := by
  have hs (j : Beam.Image) : ‖Beam.sign j‖ = 1 := by
    unfold Beam.sign
    split <;> simp
  have he (y : Plane) : doublePulse e T X l i W V f h z Y p q t t' y =
      (Beam.sign (l i) * Beam.sign (l (i+1))) *
        timed W V f t t' h (routeFoci z (developments e l) Y i p q) y := by
    have ha : trail (e i) z (Y (previous i)) y (l i).1 (l i).2 =
        dist y (Path.iso z (imageWord (e i) (l i).1 (l i).2) (Y (previous i))) :=
      (Reflection.trail_left ⟨e i,(l i).1,(l i).2⟩ z _ _)
    have hb : trail (e (i+1)) z y (Y (i+1)) (l (i+1)).1 (l (i+1)).2 =
        dist y (Path.iso z (developments e l (i+1)) (Y (i+1))) := dist_comm _ _
    simp only [doublePulse,Beam.pulse,beams,ha,hb,timed,p₁,p₂,routeFoci,developments,
      List.reverse_reverse]
    ring
  simp_rw [he]
  rw [integral_const_mul,norm_mul,norm_mul,hs,hs,one_mul,one_mul]

end Polygon.Transfer.NormalForm.Sectors

