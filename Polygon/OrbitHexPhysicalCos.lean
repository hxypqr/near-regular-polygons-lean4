import Polygon.OrbitHexPhysicalLegs

/-! Exact scalar products of both directions of each of the physical arms. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ}

def look (i : Label) (v : Plane) := InnerProductGeometry.angle (side i) v

lemma look_cos (i : Label) (v : Plane) : cos (look i v) = inner ℝ (side i) v / ‖v‖ := by
  rw [look,InnerProductGeometry.cos_angle,side_unit (by decide),one_mul]

lemma cosO01 (hb : 0 < b) : cos (look 0 (ray 0 1 (w01 b))) = C b := by
  have hd : inner ℝ (side (0 : Label)) (ray 0 1 (w01 b)) = 1+18*(b:ℝ) := by
    rw [side,show (0 : Label)+1 = 1 by decide,v0,v1,lat_sub,rayO01 hb,lat_inner]
    ring
  have hn : ‖ray 0 1 (w01 b)‖ = √(radicand b) := by
    apply shortNorm
    rw [rayO01 hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn,C]

lemma cosI01 (hb : 0 < b) : cos (look 1 (ray 1 0 ((w01 b).reverse))) = (18*(b:ℝ)-1/2)/√(radicand b) := by
  have hd : inner ℝ (side (1 : Label)) (ray 1 0 ((w01 b).reverse)) = 18*(b:ℝ)-1/2 := by
    rw [side,show (1 : Label)+1 = 2 by decide,v1,v2,lat_sub,rayI01 hb,lat_inner]
    ring
  have hn : ‖ray 1 0 ((w01 b).reverse)‖ = √(radicand b) := by
    apply shortNorm
    rw [rayI01 hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn]

lemma cosO12 (hb : 0 < b) : cos (look 1 (ray 1 2 (w12 b))) = C b := by
  have hd : inner ℝ (side (1 : Label)) (ray 1 2 (w12 b)) = 1+18*(b:ℝ) := by
    rw [side,show (1 : Label)+1 = 2 by decide,v1,v2,lat_sub,rayO12 hb,lat_inner]
    ring
  have hn : ‖ray 1 2 (w12 b)‖ = √(radicand b) := by
    apply shortNorm
    rw [rayO12 hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn,C]

lemma cosI12 (hb : 0 < b) : cos (look 2 (ray 2 1 ((w12 b).reverse))) = (18*(b:ℝ)-1/2)/√(radicand b) := by
  have hd : inner ℝ (side (2 : Label)) (ray 2 1 ((w12 b).reverse)) = 18*(b:ℝ)-1/2 := by
    rw [side,show (2 : Label)+1 = 3 by decide,v2,v3,lat_sub,rayI12 hb,lat_inner]
    ring
  have hn : ‖ray 2 1 ((w12 b).reverse)‖ = √(radicand b) := by
    apply shortNorm
    rw [rayI12 hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn]

lemma cosO20 (hb : 0 < b) : cos (look 2 (ray 2 0 (w20 b true))) = -S b := by
  have hd : inner ℝ (side (2 : Label)) (ray 2 0 (w20 b true)) = 54*(b:ℝ) := by
    rw [side,show (2 : Label)+1 = 3 by decide,v2,v3,lat_sub,rayO20 hb,lat_inner]
    ring
  have hn : ‖ray 2 0 (w20 b true)‖ = √3*√(radicand b) := by
    apply longNorm
    rw [rayO20 hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn,S]
  have hp := rad_pos b
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

lemma cosI20 (hb : 0 < b) : cos (look 0 (ray 0 2 ((w20 b true).reverse))) = (18*(b:ℝ)+1/2)*√3/√(radicand b) := by
  have hd : inner ℝ (side (0 : Label)) (ray 0 2 ((w20 b true).reverse)) = 54*(b:ℝ)+3/2 := by
    rw [side,show (0 : Label)+1 = 1 by decide,v0,v1,lat_sub,rayI20 hb,lat_inner]
    ring
  have hn : ‖ray 0 2 ((w20 b true).reverse)‖ = √3*√(radicand b) := by
    apply longNorm
    rw [rayI20 hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn]
  have hp := rad_pos b
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

lemma cosOalt (hb : 0 < b) : cos (look 2 (ray 2 0 (w20 b false))) = -√3/2/√(radicand b) := by
  have hd : inner ℝ (side (2 : Label)) (ray 2 0 (w20 b false)) = -3/2 := by
    rw [side,show (2 : Label)+1 = 3 by decide,v2,v3,lat_sub,rayOalt hb,lat_inner]
    ring
  have hn : ‖ray 2 0 (w20 b false)‖ = √3*√(radicand b) := by
    apply longNorm
    rw [rayOalt hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn]
  have hp := rad_pos b
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma cosIalt (hb : 0 < b) : cos (look 0 (ray 0 2 ((w20 b false).reverse))) = -(-√3/2/√(radicand b)) := by
  have hd : inner ℝ (side (0 : Label)) (ray 0 2 ((w20 b false).reverse)) = 3/2 := by
    rw [side,show (0 : Label)+1 = 1 by decide,v0,v1,lat_sub,rayIalt hb,lat_inner]
    ring
  have hn : ‖ray 0 2 ((w20 b false).reverse)‖ = √3*√(radicand b) := by
    apply longNorm
    rw [rayIalt hb,lat_sq,radicand]
    push_cast
    ring
  rw [look_cos,hd,hn]
  have hp := rad_pos b
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end Polygon.Hexagon.Physical

