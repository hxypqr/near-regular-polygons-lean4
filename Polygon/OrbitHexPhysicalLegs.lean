import Polygon.OrbitHexPhysicalWord

/-! Endpoint vectors and leg lengths for the actual unfolded rays. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ}

def ray (i j : Label) (w : Word) := unfolded j w 0 - point i 0

lemma fixed00 : fire 0 (lat 1 0) = lat 1 0 := by norm_num [f0]
lemma fixed11 : fire 1 (lat 0 1) = lat 0 1 := by norm_num [f1]
lemma fixed12 : fire 1 (lat (-1) 1) = lat (-1) 1 := by norm_num [f1]

lemma rayO01 (hb : 0 < b) : ray 0 1 (w01 b) = lat (-1-36*b) (1) := by
  rw [ray,unfolded_eq,point_zero,w01,v0,v1,(aux01_move b).forward_tail (aux01_head hb),f0,lat_sub]
  congr 1 <;> ring

lemma rayI01 (hb : 0 < b) : ray 1 0 ((w01 b).reverse) = lat (1) (-1-36*b) := by
  rw [ray,unfolded_eq,point_zero,w01,v0,v1,(aux01_move b).back_tail (aux01_head hb) 1 0 fixed00,lat_sub]
  congr 1 <;> ring

lemma rayO12 (hb : 0 < b) : ray 1 2 (w12 b) = lat (-1) (-36*b) := by
  rw [ray,unfolded_eq,point_zero,w12,v1,v2,(aux12_move b).forward_tail (aux12_head hb),f1,lat_sub]
  congr 1 <;> ring

lemma rayI12 (hb : 0 < b) : ray 2 1 ((w12 b).reverse) = lat (1+36*b) (-36*b) := by
  rw [ray,unfolded_eq,point_zero,w12,v1,v2,(aux12_move b).back_tail (aux12_head hb) 0 1 fixed11,lat_sub]
  congr 1 <;> ring

lemma rayO20 (hb : 0 < b) : ray 2 0 (w20 b true) = lat (2+36*b) (-1-72*b) := by
  rw [ray,unfolded_eq,point_zero,w20,if_pos rfl,v2,v0,(aux02_move b).back_tail (aux02_head hb) 1 0 fixed00,lat_sub]
  congr 1 <;> ring

lemma rayI20 (hb : 0 < b) : ray 0 2 ((w20 b true).reverse) = lat (-1-72*b) (2+36*b) := by
  rw [ray,unfolded_eq,point_zero,w20,if_pos rfl,List.reverse_reverse,v2,v0,(aux02_move b).forward_tail (aux02_head hb),f0,lat_sub]
  congr 1 <;> ring

lemma rayOalt (hb : 0 < b) : ray 2 0 (w20 b false) = lat (1+72*b) (1-36*b) := by
  rw [ray,unfolded_eq,point_zero,w20,if_neg Bool.false_ne_true,v2,v0,(auxAlt_move b).forward_tail (auxAlt_head hb),f1,lat_sub]
  congr 1 <;> ring

lemma rayIalt (hb : 0 < b) : ray 0 2 ((w20 b false).reverse) = lat (-2-36*b) (1-36*b) := by
  rw [ray,unfolded_eq,point_zero,w20,if_neg Bool.false_ne_true,v2,v0,(auxAlt_move b).back_tail (auxAlt_head hb) (-1) 1 fixed12,lat_sub]
  congr 1 <;> ring

lemma shortNorm {v : Plane} (h : ‖v‖^2 = (radicand b:ℝ)) : ‖v‖ = √(radicand b) := by
  rw [← h,sqrt_sq (norm_nonneg _)]

lemma longNorm {v : Plane} (h : ‖v‖^2 = 3*(radicand b:ℝ)) : ‖v‖ = √3*√(radicand b) := by
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 3),← h,sqrt_sq (norm_nonneg _)]

lemma norm01 (hb : 0 < b) : ‖ray 0 1 (w01 b)‖ = √(radicand b) := by
  apply shortNorm
  rw [rayO01 hb,lat_sq,radicand]
  push_cast
  ring

lemma norm12 (hb : 0 < b) : ‖ray 1 2 (w12 b)‖ = √(radicand b) := by
  apply shortNorm
  rw [rayO12 hb,lat_sq,radicand]
  push_cast
  ring

lemma norm20 (hb : 0 < b) (o : Bool) : ‖ray 2 0 (w20 b o)‖ = √3*√(radicand b) := by
  apply longNorm
  cases o
  · rw [rayOalt hb,lat_sq,radicand]; push_cast; ring
  · rw [rayO20 hb,lat_sq,radicand]; push_cast; ring

lemma rad_pos (b : ℕ) : 0 < √(radicand b) := Real.sqrt_pos.mpr (by exact_mod_cast radicand_pos b)

def leg01 (hb : 0 < b) : Leg 6 :=
  ⟨0,1,w01 b,sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖ray 0 1 (w01 b)‖ by
    rw [norm01 hb]; exact rad_pos b))⟩

def leg12 (hb : 0 < b) : Leg 6 :=
  ⟨1,2,w12 b,sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖ray 1 2 (w12 b)‖ by
    rw [norm12 hb]; exact rad_pos b))⟩

def leg20 (hb : 0 < b) (o : Bool) : Leg 6 :=
  ⟨2,0,w20 b o,sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖ray 2 0 (w20 b o)‖ by
    rw [norm20 hb]; exact mul_pos (by positivity) (rad_pos b)))⟩

def legs (hb : 0 < b) (o : Bool) : Fin 3 → Leg 6 :=
  ![leg01 (by decide : 0 < 17),leg12 (by decide : 0 < 24),leg20 hb o]

lemma L01 (hb : 0 < b) : (leg01 hb).length 0 = √(radicand b) := norm01 hb
lemma L12 (hb : 0 < b) : (leg12 hb).length 0 = √(radicand b) := norm12 hb
lemma L20 (hb : 0 < b) (o : Bool) : (leg20 hb o).length 0 = √3*√(radicand b) := norm20 hb o

lemma legs_length (hb : 0 < b) (o : Bool) :
    totalLength (legs hb o) 0 = √(radicand 17) + √(radicand 24) + √3*√(radicand b) := by
  simp [totalLength,Fin.sum_univ_succ,legs,L01,L12,L20,add_assoc]

end Polygon.Hexagon.Physical

