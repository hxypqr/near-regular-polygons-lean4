import Polygon.OrbitHexPhysicalDistance
import Polygon.OrbitHexPhysicalCos

/-! Transport of the reflection words by the marked hexagon action. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer DihedralGroup

abbrev Group := DihedralGroup 6

def reflectVia (a b p : Plane) :=
  a + (2 * inner ℝ (b-a) (p-a) / ‖b-a‖^2) • (b-a) - (p-a)

lemma via_swap (a b p : Plane) : reflectVia a b p = reflectVia b a p := by
  by_cases h : b = a
  · rw [h]
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have he : 2 * inner ℝ (a-b) (p-b) / ‖a-b‖^2 =
      2 - 2 * inner ℝ (b-a) (p-a) / ‖b-a‖^2 := by
    rw [← neg_sub b a,show p-b=p-a-(b-a) by abel,inner_neg_left,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_neg]
    field_simp
    ring
  rw [reflectVia,reflectVia,he]
  module

lemma via_map (g : Group) (a b p : Plane) :
    reflectVia (ortho g a) (ortho g b) (ortho g p) = ortho g (reflectVia a b p) := by
  simp only [reflectVia,← map_sub,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.norm_map,
    ← map_smul,← map_add]

lemma via (i : Label) (x : space 6) (p : Plane) :
    reflectSide i x p = reflectVia (point i x) (point (i+1) x) p := rfl

lemma point_act (g : Group) (i : Label) (x : space 6) :
    point (perm g i) (act g x) = ortho g (point i x) := (symmetry g i x).symm

def face : Group → Label → Label
  | r m, i => perm (r m) i
  | sr m, i => perm (sr m) (i+1)

lemma next_r (m : ZMod 6) (i : Label) : perm (r m) i + 1 = perm (r m) (i+1) := by
  change posIdx m + i + 1 = posIdx m + (i+1)
  abel

lemma next_sr (m : ZMod 6) (i : Label) : perm (sr m) (i+1) + 1 = perm (sr m) i := by
  change -(posIdx m + (i+1)) + 1 = -(posIdx m + i)
  abel

lemma reflect_act (g : Group) (i : Label) (x : space 6) (p : Plane) :
    reflectSide (face g i) (act g x) (ortho g p) = ortho g (reflectSide i x p) := by
  rw [via,via]
  cases g with
  | r m => rw [face,next_r,point_act,point_act,via_map]
  | sr m => rw [face,next_sr,point_act,point_act,via_map,via_swap]

lemma unfolded_act (g : Group) (j : Label) (w : Word) (x : space 6) :
    unfolded (perm g j) (w.map (face g)) (act g x) = ortho g (unfolded j w x) := by
  induction w with
  | nil => exact point_act g j x
  | cons i w ih => simp only [List.map_cons,unfolded,ih,reflect_act]

lemma ray_act (g : Group) (i j : Label) (w : Word) :
    ray (perm g i) (perm g j) (w.map (face g)) = ortho g (ray i j w) := by
  have he := unfolded_act g j w 0
  have hp := point_act g i 0
  rw [map_zero] at he hp
  rw [ray,ray,he,hp,map_sub]

def place (g : Group) (p : Leg 6) : Leg 6 where
  start := perm g p.start
  finish := perm g p.finish
  word := p.word.map (face g)
  nonzero := by
    apply sub_ne_zero.mp
    change ray _ _ _ ≠ 0
    rw [ray_act]
    exact (map_ne_zero_iff _ (ortho g).injective).mpr (sub_ne_zero.mpr p.nonzero)

lemma place_one (p : Leg 6) : place 1 p = p := by
  have hf : face 1 = id := funext fun i => perm_one i
  simp [place,perm_one,hf]

lemma place_length (g : Group) (p : Leg 6) (x : space 6) :
    (place g p).length (act g x) = p.length x := by
  simp only [place,Leg.length,unfolded_act,point_act,← map_sub,LinearIsometryEquiv.norm_map]

lemma place_out (g : Group) (p : Leg 6) : outgoing (place g p) = ortho g (outgoing p) :=
  ray_act g p.start p.finish p.word

lemma place_in (g : Group) (p : Leg 6) : incoming (place g p) = ortho g (incoming p) := by
  change ray (perm g p.finish) (perm g p.start) (p.word.map (face g)).reverse = _
  rw [← List.map_reverse,ray_act]
  rfl

def back (i : Label) := vertex 6 (i-1) - vertex 6 i
def backLook (i : Label) (v : Plane) := InnerProductGeometry.angle (back i) v

lemma look_r (m : ZMod 6) (i : Label) (v : Plane) :
    look (perm (r m) i) (ortho (r m) v) = look i v := by
  have he : side (perm (r m) i) = ortho (r m) (side i) := by
    rw [side,side,next_r,map_sub,ortho_vertex,ortho_vertex]
  rw [look,look,he]
  simp only [InnerProductGeometry.angle,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.norm_map]

lemma look_sr (m : ZMod 6) (i : Label) (v : Plane) :
    look (perm (sr m) i) (ortho (sr m) v) = backLook i v := by
  have h := next_sr m (i-1)
  rw [sub_add_cancel] at h
  have he : side (perm (sr m) i) = ortho (sr m) (back i) := by
    rw [side,back,h,map_sub (ortho (sr m)),ortho_vertex,ortho_vertex]
  rw [look,backLook,he]
  simp only [InnerProductGeometry.angle,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.norm_map]

end Polygon.Hexagon.Physical

