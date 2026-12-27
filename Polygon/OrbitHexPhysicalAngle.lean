import Polygon.OrbitHexRays

/-! Folding the directions in the marked coordinate frame, using only
cosines of unoriented rays. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real Transfer

variable {b : ℕ}

def poly (v : ℝ) := (1+v*(3-4*v^2))/2

lemma z_poly (x : ℝ) : z 6 x = poly (cos x) := by
  rw [z_hex rfl,cos_three_mul,poly]
  ring

lemma poly_neg (v : ℝ) : poly (-v) = 1-poly v := by
  unfold poly
  ring

lemma poly_C (b : ℕ) : poly (C b) = X b := by
  unfold poly X
  ring

lemma poly_S (b : ℕ) : poly (S b) = Y b := by
  unfold poly Y
  ring

lemma poly_div (a : ℝ) (b : ℕ) :
    poly (a/√(radicand b)) =
    (1+a * (3*(radicand b:ℝ)-4*a^2)/((radicand b:ℝ)*√(radicand b)))/2 := by
  have h : 0 < (radicand b:ℝ) := by exact_mod_cast radicand_pos b
  rw [poly,div_pow,sq_sqrt h.le]
  field_simp

lemma poly_in (b : ℕ) : poly ((18*(b:ℝ)-1/2)/√(radicand b)) = X b := by
  rw [← poly_C,C,poly_div,poly_div]
  congr 3
  unfold radicand
  push_cast
  ring

lemma poly_long (b : ℕ) : poly ((18*(b:ℝ)+1/2)*√3/√(radicand b)) = Y b := by
  rw [← poly_S,S,poly_div,poly_div]
  simp only [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  congr 3
  unfold radicand
  push_cast
  ring

lemma poly_alt (b : ℕ) : poly (-√3/2/√(radicand b)) = Y b := by
  rw [← poly_S,S,poly_div,poly_div]
  simp only [mul_pow,div_pow,neg_sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  congr 3
  unfold radicand
  push_cast
  ring

lemma Y_bounds (hb : 0 < b) : 1/4 < Y b ∧ Y b < 3/4 := by
  obtain ⟨hc,hc'⟩ := C_bounds hb
  have hn := normalized b
  have h₁ : 0 < 3-4*S b^2 := by nlinarith
  have h₂ : 3-4*S b^2 < 1/2 := by nlinarith
  have ha : -1 < S b := by nlinarith
  have hb' : S b < 1 := by nlinarith
  rw [← poly_S,poly]
  constructor <;> nlinarith

lemma joint_of_z {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) (wedge 6))
    (hy : y ∈ Set.Ioo (0:ℝ) (wedge 6)) (hv : 1 < z 6 x + z 6 y) :
    StrictJoint 6 x y := by
  have h : cos (π^2 / wedge 6) = 0 := by
    rw [double_angle (by decide),cos_add_pi]
    unfold OrbitMark.Closing.beta OrbitMark.Closing.M
    norm_num
  have ht : cos (π*(x-y) / wedge 6) * cos (π*(x+y) / wedge 6) < 0 := by
    rw [mul_sub,mul_add,sub_div,add_div,square_identity]
    unfold z s at hv
    linarith
  constructor
  · exact hx
  · exact hy
  · rw [h]
    exact (left_ne_zero_of_mul ht.ne).symm
  · rw [h]
    exact (right_ne_zero_of_mul ht.ne).symm

lemma angle_inside {u v : Plane}
    (hz : 1/4 < z 6 (InnerProductGeometry.angle u v))
    (hc : -1/2 < cos (InnerProductGeometry.angle u v)) :
    InnerProductGeometry.angle u v ∈ Set.Ioo (0:ℝ) (wedge 6) := by
  have h₀ := InnerProductGeometry.angle_nonneg u v
  have h₁ := InnerProductGeometry.angle_le_pi u v
  have hw : wedge 6 = π - π/3 := by unfold wedge; norm_num; ring
  refine ⟨h₀.lt_of_ne ?_,?_⟩
  · intro he
    rw [← he,z_poly,cos_zero,poly] at hz
    norm_num at hz
  · by_contra! hle
    have h := Real.strictAntiOn_cos.antitoneOn
      (show wedge 6 ∈ Set.Icc (0:ℝ) π by rw [hw]; constructor <;> linarith [pi_pos])
      ⟨h₀,h₁⟩ hle
    rw [hw,cos_pi_sub,cos_pi_div_three] at h
    linarith

end Polygon.Hexagon.Physical

