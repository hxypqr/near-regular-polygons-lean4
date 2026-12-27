import Polygon.OrbitHexPhysicalMove
import Polygon.OrbitHexPhysicalCircuit

/-! Mirroring a joint reads its angle from the other incident side.
The two short words then exchange endpoint angles, and the long words
exchange both endpoints and placements. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ}

lemma back_norm (i : Label) : ‖back i‖ = 1 := by
  have he : back i = -side (i-1) := by rw [back,side,sub_add_cancel,neg_sub]
  rw [he,norm_neg,side_unit (by decide)]

lemma equal_look (i j : Label) (u v : Plane)
    (hd : inner ℝ (back i) u = inner ℝ (side j) v) (hn : ‖u‖ = ‖v‖) :
    backLook i u = look j v := by
  rw [look,backLook,InnerProductGeometry.angle,InnerProductGeometry.angle,
    hd,back_norm,hn,side_unit (by decide)]

lemma ray_rev (i j : Label) (w : Word) : ‖ray i j w.reverse‖ = ‖ray j i w‖ :=
  congrFun (arm_reverse j i w).symm 0

lemma backO01 (hb : 0 < b) :
    backLook 0 (ray 0 1 (w01 b)) = look 1 (ray 1 0 ((w01 b).reverse)) := by
  apply equal_look
  · rw [back,side,show (0:Label)-1 = 5 by decide,show (1:Label)+1 = 2 by decide,
      v0,v5,v1,v2,lat_sub,lat_sub,rayO01 hb,rayI01 hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev]

lemma backI01 (hb : 0 < b) :
    backLook 1 (ray 1 0 ((w01 b).reverse)) = look 0 (ray 0 1 (w01 b)) := by
  apply equal_look
  · rw [back,side,show (1:Label)-1 = 0 by decide,show (0:Label)+1 = 1 by decide,
      v1,v0,lat_sub,lat_sub,rayI01 hb,rayO01 hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev]

lemma backO12 (hb : 0 < b) :
    backLook 1 (ray 1 2 (w12 b)) = look 2 (ray 2 1 ((w12 b).reverse)) := by
  apply equal_look
  · rw [back,side,show (1:Label)-1 = 0 by decide,show (2:Label)+1 = 3 by decide,
      v1,v0,v2,v3,lat_sub,lat_sub,rayO12 hb,rayI12 hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev]

lemma backI12 (hb : 0 < b) :
    backLook 2 (ray 2 1 ((w12 b).reverse)) = look 1 (ray 1 2 (w12 b)) := by
  apply equal_look
  · rw [back,side,show (2:Label)-1 = 1 by decide,show (1:Label)+1 = 2 by decide,
      v2,v1,lat_sub,lat_sub,rayI12 hb,rayO12 hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev]

lemma backO20 (hb : 0 < b) :
    backLook 2 (ray 2 0 (w20 b true)) = look 0 (ray 0 2 ((w20 b false).reverse)) := by
  apply equal_look
  · rw [back,side,show (2:Label)-1 = 1 by decide,show (0:Label)+1 = 1 by decide,
      v2,v1,v0,lat_sub,lat_sub,rayO20 hb,rayIalt hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev,norm20 hb,norm20 hb]

lemma backIalt (hb : 0 < b) :
    backLook 0 (ray 0 2 ((w20 b false).reverse)) = look 2 (ray 2 0 (w20 b true)) := by
  apply equal_look
  · rw [back,side,show (0:Label)-1 = 5 by decide,show (2:Label)+1 = 3 by decide,
      v0,v5,v2,v3,lat_sub,lat_sub,rayIalt hb,rayO20 hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev,norm20 hb,norm20 hb]

lemma backOalt (hb : 0 < b) :
    backLook 2 (ray 2 0 (w20 b false)) = look 0 (ray 0 2 ((w20 b true).reverse)) := by
  apply equal_look
  · rw [back,side,show (2:Label)-1 = 1 by decide,show (0:Label)+1 = 1 by decide,
      v2,v1,v0,lat_sub,lat_sub,rayOalt hb,rayI20 hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev,norm20 hb,norm20 hb]

lemma backI20 (hb : 0 < b) :
    backLook 0 (ray 0 2 ((w20 b true).reverse)) = look 2 (ray 2 0 (w20 b false)) := by
  apply equal_look
  · rw [back,side,show (0:Label)-1 = 5 by decide,show (2:Label)+1 = 3 by decide,
      v0,v5,v2,v3,lat_sub,lat_sub,rayI20 hb,rayOalt hb,lat_inner,lat_inner]
    ring
  · rw [ray_rev,norm20 hb,norm20 hb]

def mirrorA (w : Fin 3 → Leg 6) (i : Fin 3) :=
  backLook (w i).start (incoming (w (i-1)))

def mirrorB (w : Fin 3 → Leg 6) (i : Fin 3) :=
  backLook (w i).start (outgoing (w i))

lemma mirrorA_ray (w : Fin 3 → Leg 6) (i : Fin 3) : mirrorA w i =
    backLook (w i).start (ray (w (i-1)).finish (w (i-1)).start (w (i-1)).word.reverse) := rfl

lemma mirrorB_ray (w : Fin 3 → Leg 6) (i : Fin 3) : mirrorB w i =
    backLook (w i).start (ray (w i).start (w i).finish (w i).word) := rfl

variable (hb : 0 < b) (o : Bool)

lemma mirror_a₀ : mirrorA (legs hb o) 0 = betaRay (legs hb (!o)) 2 := by
  have he : mirrorA (legs hb o) 0 = backLook 0 (ray 0 2 ((w20 b o).reverse)) := by
    rw [mirrorA_ray]
    rfl
  rw [he,eq_b₂]
  cases o
  · exact backIalt hb
  · exact backI20 hb

lemma mirror_b₀ : mirrorB (legs hb o) 0 = alpha (legs hb o) 1 := by
  have he : mirrorB (legs hb o) 0 = backLook 0 (ray 0 1 (w01 17)) := by
    rw [mirrorB_ray]
    rfl
  rw [he,eq_a₁]
  exact backO01 (by decide)

lemma mirror_a₁ : mirrorA (legs hb o) 1 = betaRay (legs hb o) 0 := by
  have he : mirrorA (legs hb o) 1 = backLook 1 (ray 1 0 ((w01 17).reverse)) := by
    rw [mirrorA_ray]
    rfl
  rw [he,eq_b₀]
  exact backI01 (by decide)

lemma mirror_b₁ : mirrorB (legs hb o) 1 = alpha (legs hb o) 2 := by
  have he : mirrorB (legs hb o) 1 = backLook 1 (ray 1 2 (w12 24)) := by
    rw [mirrorB_ray]
    rfl
  rw [he,eq_a₂]
  exact backO12 (by decide)

lemma mirror_a₂ : mirrorA (legs hb o) 2 = betaRay (legs hb o) 1 := by
  have he : mirrorA (legs hb o) 2 = backLook 2 (ray 2 1 ((w12 24).reverse)) := by
    rw [mirrorA_ray]
    rfl
  rw [he,eq_b₁]
  exact backI12 (by decide)

lemma mirror_b₂ : mirrorB (legs hb o) 2 = alpha (legs hb (!o)) 0 := by
  have he : mirrorB (legs hb o) 2 = backLook 2 (ray 2 0 (w20 b o)) := by
    rw [mirrorB_ray]
    rfl
  rw [he,eq_a₀]
  cases o
  · exact backOalt hb
  · exact backO20 hb

end Polygon.Hexagon.Physical

