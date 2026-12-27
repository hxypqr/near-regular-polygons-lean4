import Polygon.OrbitHexRays

/-! The Eisenstein coordinates of the marked unit hexagon.
The reference frame in the marked slice is the paper's frame rotated by π/6. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

abbrev Label := Fin 6
abbrev Word := List Label

def lat (a b : ℝ) : Plane := !₂[a+b/2,√3*b/2]

lemma lat_add (a b c d : ℝ) : lat a b + lat c d = lat (a+c) (b+d) := by
  ext i; fin_cases i <;> simp [lat] <;> ring

lemma lat_sub (a b c d : ℝ) : lat a b - lat c d = lat (a-c) (b-d) := by
  ext i; fin_cases i <;> simp [lat] <;> ring

lemma lat_smul (t a b : ℝ) : t • lat a b = lat (t*a) (t*b) := by
  ext i; fin_cases i <;> simp [lat] <;> ring

lemma lat_inner (a b c d : ℝ) : inner ℝ (lat a b) (lat c d) =
    a*c + (a*d+b*c)/2 + b*d := by
  simp [lat,PiLp.inner_apply,Fin.sum_univ_two]
  linear_combination (b*d/4) * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma lat_sq (a b : ℝ) : ‖lat a b‖^2 = a^2 + a*b + b^2 := by
  rw [← real_inner_self_eq_norm_sq,lat_inner]
  ring

lemma r6 : radius 6 = 1 := by norm_num [radius,sin_pi_div_six]

lemma v0 : vertex 6 0 = lat 1 0 := by
  have h : OrbitMark.angle (0 : Label) = 0 := by norm_num [OrbitMark.angle]
  rw [vertex_coords,h,r6]
  ext j
  fin_cases j <;> norm_num [lat]

lemma v1 : vertex 6 1 = lat 0 1 := by
  have h : OrbitMark.angle (1 : Label) = π/3 := by norm_num [OrbitMark.angle]; ring
  rw [vertex_coords,h,r6,cos_pi_div_three,sin_pi_div_three]
  ext j
  fin_cases j <;> norm_num [lat]

lemma v2 : vertex 6 2 = lat (-1) 1 := by
  have h : OrbitMark.angle (2 : Label) = π-π/3 := by norm_num [OrbitMark.angle]; ring
  rw [vertex_coords,h,r6,Real.cos_pi_sub,Real.sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
  ext j
  fin_cases j <;> norm_num [lat]

lemma v3 : vertex 6 3 = lat (-1) 0 := by
  have h : OrbitMark.angle (3 : Label) = π := by norm_num [OrbitMark.angle]; ring
  rw [vertex_coords,h,r6]
  ext j
  fin_cases j <;> norm_num [lat]

lemma v4 : vertex 6 4 = lat 0 (-1) := by
  have h : OrbitMark.angle (4 : Label) = π/3+π := by norm_num [OrbitMark.angle]; ring
  rw [vertex_coords,h,r6,Real.cos_add_pi,Real.sin_add_pi,cos_pi_div_three,sin_pi_div_three]
  ext j
  fin_cases j <;> norm_num [lat]; ring

lemma v5 : vertex 6 5 = lat 1 (-1) := by
  have h : OrbitMark.angle (5 : Label) = π-π/3+π := by norm_num [OrbitMark.angle]; ring
  rw [vertex_coords,h,r6,Real.cos_add_pi,Real.sin_add_pi,Real.cos_pi_sub,Real.sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
  ext j
  fin_cases j <;> norm_num [lat]; ring

lemma point_zero (i : Label) : point i 0 = vertex 6 i := by simp [point]

def fire (i : Label) (x : Plane) := reflectSide i 0 x

lemma fire_eq (i : Label) (x : Plane) :
    fire i x = vertex 6 i + (2 * inner ℝ (side i) (x-vertex 6 i)) • side i - (x-vertex 6 i) := by
  rw [fire,reflectSide,movedSide_zero,side_unit (by decide),point_zero,one_pow,div_one]

lemma f0 (a b : ℝ) : fire 0 (lat a b) = lat (1-b) (1-a) := by
  rw [fire_eq,side,show (0 : Label) + 1 = 1 by decide,v0,v1]
  simp only [lat_sub,lat_inner,lat_smul,lat_add]
  congr 1 <;> ring

lemma f1 (a b : ℝ) : fire 1 (lat a b) = lat (a+b-1) (2-b) := by
  rw [fire_eq,side,show (1 : Label) + 1 = 2 by decide,v1,v2]
  simp only [lat_sub,lat_inner,lat_smul,lat_add]
  congr 1 <;> ring

lemma f2 (a b : ℝ) : fire 2 (lat a b) = lat (-2-a) (1+a+b) := by
  rw [fire_eq,side,show (2 : Label) + 1 = 3 by decide,v2,v3]
  simp only [lat_sub,lat_inner,lat_smul,lat_add]
  congr 1 <;> ring

lemma f3 (a b : ℝ) : fire 3 (lat a b) = lat (-1-b) (-1-a) := by
  rw [fire_eq,side,show (3 : Label) + 1 = 4 by decide,v3,v4]
  simp only [lat_sub,lat_inner,lat_smul,lat_add]
  congr 1 <;> ring

lemma f4 (a b : ℝ) : fire 4 (lat a b) = lat (1+a+b) (-2-b) := by
  rw [fire_eq,side,show (4 : Label) + 1 = 5 by decide,v4,v5]
  simp only [lat_sub,lat_inner,lat_smul,lat_add]
  congr 1 <;> ring

lemma f5 (a b : ℝ) : fire 5 (lat a b) = lat (2-a) (-1+a+b) := by
  rw [fire_eq,side,show (5 : Label) + 1 = 0 by decide,v5,v0]
  simp only [lat_sub,lat_inner,lat_smul,lat_add]
  congr 1 <;> ring

end Polygon.Hexagon.Physical
