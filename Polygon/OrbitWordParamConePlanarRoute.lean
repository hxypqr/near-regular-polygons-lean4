import Polygon.OrbitWordParamConePlanarSheets
import Polygon.OrbitSpatialFront

/-! # Smooth planar phases in Cartesian coordinates, also on the boundary -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}


def trail (i : Fin N) (z : space N) (x y : Plane) (e : Bool) (j : ℤ) :=
  dist (Shear.Path.iso z (imageWord i e j).reverse y) x

def routes (i : Fin N) (x y : Plane) (T : ℝ) : Bool → Finset ℤ :=
  planeList (readings i x y 0) T

lemma iso_joint (hn : 3 ≤ N) (x y : Plane) (l : List (Fin N)) :
    ContDiffAt ℝ ∞ (fun q : space N × Plane × Plane => Shear.Path.iso q.1 l q.2.2)
      (0,x,y) := by
  induction l with
  | nil => exact contDiffAt_snd.snd
  | cons i w ih =>
    have hs : ContDiffAt ℝ ∞ (fun q : space N × Plane × Plane => movedSide i q.1)
        (0,x,y) := by
      simp_rw [movedSide_eq]
      exact contDiffAt_const.add ((OrbitMark.delta i).contDiff.contDiffAt.comp _ contDiffAt_fst)
    have hp : ContDiffAt ℝ ∞ (fun q : space N × Plane × Plane => point i q.1)
        (0,x,y) :=
      contDiffAt_const.add ((read i).contDiff.contDiffAt.comp _ contDiffAt_fst)
    have hv := ih.sub hp
    have hq := (contDiffAt_const (c := (2:ℝ))).mul (hs.inner ℝ hv)
    have hd : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
    exact (hp.add ((hq.div (hs.norm_sq ℝ) hd).smul hs)).sub hv

lemma trail_smooth (hn : 3 ≤ N) {e : Bool} {j : ℤ} (h : 0 < trail i 0 x y e j) :
    ContDiffAt ℝ ∞ (fun q : space N × Plane × Plane => trail i q.1 q.2.1 q.2.2 e j)
      (0,x,y) := by
  unfold trail at *
  simp only [dist_eq_norm] at *
  exact ((iso_joint hn _ _ _).sub contDiffAt_snd.fst).norm ℝ (norm_pos_iff.mp h)

lemma route_eq (G : Tail.Fan.NormalData K z) (i : Fin N)
    (hd : Tail.Fan.delta z i < π/2) (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts)
    {e : Bool} {j : ℤ} (hv : visible (readings i x y z e) j) :
    distanceAt (readings i x y z e) j = trail i z x y e j := by
  have hs := (in_sector G i x).mp (interior_mono (body_sector G i) hx)
  have ht := (in_sector G i y).mp (interior_mono (body_sector G i) hy)
  exact closed_distance G i hd (interior_subset hx) (interior_subset hy)
    (norm_pos_iff.mp (Sector.azimuth_data (G.gap i) hs).1)
    (norm_pos_iff.mp (Sector.azimuth_data (G.gap i) ht).1) hv.le

theorem route_data (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : x ≠ point (i+1) 0) (hy' : y ≠ point (i+1) 0) (hT : 0 < T)
    (e : Bool) (j : ℤ) (hj : j ∈ routes i x y T e) :
    trail i 0 x y e j = T ∧
    ContDiffAt ℝ ∞ (fun q : space N × Plane × Plane => trail i q.1 q.2.1 q.2.2 e j)
      (0,x,y) := by
  obtain ⟨hv,he⟩ := (mem_arrivals (x:=readings i x y 0 e) (T:=T)
    (sub_pos.mpr (G.gap i).2) j).mp hj
  have h : trail i 0 x y e j = T := (closed_distance G i (obtuse_zero h₅ i) hx hy
    (frame_nonzero _ _ hx') (frame_nonzero _ _ hy') hv.le).symm.trans he
  exact ⟨h,trail_smooth (by omega) (h.symm ▸ hT)⟩

end Polygon.Transfer.NormalForm.Sectors
