import Polygon.OrbitRouteWallFrame

/-! # The exact odd continuation in two moving wall charts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real CornerRate Set OrbitMark Tail.Fan Cone
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n} {x y : Plane}
    {e f : Bool}

def sheet (z : space n) (i : Fin n) (e f b : Bool) (x y : Plane) : Rays :=
  ((π-Tail.Fan.delta z i,signedAngle (coord z i e x) (coord z i f y) b),
    ‖centerFrame z i x‖,‖centerFrame z i y‖)

def full (W : Slab) (z : space n) (i : Fin n) (e f : Bool) (x y : Plane) (h p t : ℝ) :=
  pair W (π-Tail.Fan.delta z i) (coord z i e x) (coord z i f y)
    ‖centerFrame z i x‖ ‖centerFrame z i y‖ h p t

lemma full_left (G : Tail.Fan.NormalData K z) (i : Fin n) (W : Slab)
    (e f : Bool) (x y : Plane) (h p t : ℝ) :
    full W z i e f (mirror z i e x) y h p t = -full W z i e f x y h p t := by
  rw [full,full,mirror_coord G,mirror_norm G,pair_left (sub_pos.mpr (G.gap i).2)]

lemma full_right (G : Tail.Fan.NormalData K z) (i : Fin n) (W : Slab)
    (e f : Bool) (x y : Plane) (h p t : ℝ) :
    full W z i e f x (mirror z i f y) h p t = -full W z i e f x y h p t := by
  rw [full,full,mirror_coord G,mirror_norm G,pair_right (sub_pos.mpr (G.gap i).2)]

lemma sheet_eq (G : Tail.Fan.NormalData K z) (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hr : centerFrame z i x ≠ 0) (hs : centerFrame z i y ≠ 0) (e f b : Bool) :
    sheet z i e f b x y = Slab.readings i x y z b := by
  rw [sheet,(regular_point G e hx hr).2,(regular_point G f hy hs).2]
  rfl

lemma full_eq (G : Tail.Fan.NormalData K z) (hx : x ∈ interior K.pts)
    (hy : y ∈ interior K.pts) (W : Slab) (i : Fin n) (e f : Bool) (h p t : ℝ) :
    full W z i e f x y h p t = wallKernel W i z x y h p t := by
  have hx' := (in_sector G i x).mp (interior_mono (body_sector G i) hx)
  have hy' := (in_sector G i y).mp (interior_mono (body_sector G i) hy)
  rw [full,coord,coord,(read_sector (G.gap i) hx' e).2,(read_sector (G.gap i) hy' f).2]
  exact (Sector.Test.weak_pair_split _ (G.gap i) hx' hy').symm

lemma left_zero (G : Tail.Fan.NormalData K z) (i : Fin n) (W : Slab)
    (e f : Bool) (x y : Plane) (h p t : ℝ)
    (hx : x ∈ Shear.Billiard.edge z (side i e)) :
    full W z i e f x y h p t = 0 := by
  have he := full_left G i W e f x y h p t
  rw [show mirror z i e x = x from Shear.Billiard.reflect_fixed hx] at he
  linear_combination (1/2) * he

lemma right_zero (G : Tail.Fan.NormalData K z) (i : Fin n) (W : Slab)
    (e f : Bool) (x y : Plane) (h p t : ℝ)
    (hy : y ∈ Shear.Billiard.edge z (side i f)) :
    full W z i e f x y h p t = 0 := by
  have he := full_right G i W e f x y h p t
  rw [show mirror z i f y = y from Shear.Billiard.reflect_fixed hy] at he
  linear_combination (1/2) * he

lemma sheet_smooth (hx : RegularPoint z i e x) (hy : RegularPoint z i f y) (b : Bool) :
    ContDiffAt ℝ ∞ (Function.uncurry (sheet z i e f b)) (x,y) := by
  have h₁ := hx.smooth.comp (x,y) (f:=Prod.fst) contDiffAt_fst
  have h₂ := hy.smooth.comp (x,y) (f:=Prod.snd) contDiffAt_snd
  have hh : ContDiffAt ℝ ∞ (fun u : Plane × Plane =>
      signedAngle (coord z i e u.1) (coord z i f u.2) b) (x,y) := by
    cases b
    · exact h₁.sub h₂
    exact h₁.add h₂
  have h₃ := ((frame_smooth z i).contDiffAt.norm ℝ hx.1).comp (x,y) (f:=Prod.fst) contDiffAt_fst
  have h₄ := ((frame_smooth z i).contDiffAt.norm ℝ hy.1).comp (x,y) (f:=Prod.snd) contDiffAt_snd
  exact (contDiffAt_const.prodMk hh).prodMk (h₃.prodMk h₄)

end Polygon.Transfer.NormalForm.Sectors.Wall
