import Polygon.OrbitShearField

/-! Angular arithmetic of a ray. Multiplying the two coordinates of a
ray by those of another gives both sum and difference laws. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real Unfolding OrbitMark InnerProductGeometry

variable {n : ℕ} {s t a b : ℝ}

def Ray (n : ℕ) (a s : ℝ) := a*cos s ∈ ground n ∧ a*sin s / sin (π/n) ∈ ground n

lemma Ray.neg (hs : Ray n a s) : Ray n a (-s) := by
  rw [Ray,cos_neg,sin_neg,mul_neg,neg_div]
  exact ⟨hs.1,(ground n).neg_mem hs.2⟩

lemma Ray.mul (hn : 3 ≤ n) (hs : Ray n a s) (ht : Ray n b t) : Ray n (a*b) (s+t) := by
  have hx := (Unfolding.sin_pos hn).ne'
  have hh : (a*sin s)*(b*sin t) ∈ ground n := by
    convert! (ground n).mul_mem ((ground n).mul_mem hs.2 ht.2) (sin_sq_mem (cos_mem n)) using 1
    field_simp
  rw [Ray,cos_add,sin_add]
  constructor
  · convert! (ground n).sub_mem ((ground n).mul_mem hs.1 ht.1) hh using 1
    ring
  convert! (ground n).add_mem ((ground n).mul_mem hs.2 ht.1)
    ((ground n).mul_mem hs.1 ht.2) using 1
  ring

lemma Ray.reduce (hn : 3 ≤ n) (hs : Ray n a s) (ht : Angular n s) : a ∈ ground n := by
  have h : Ray n 1 (-s) := by simpa [Ray,Angular] using (show Angular n (-s) from ht.neg)
  simpa using (hs.mul hn h).1

lemma Ray.of_vector (hn : 3 ≤ n) {p w : Plane}
    (hw : Point n w) (hu : ‖w‖ = 1) (hp : Point n p) :
    Ray n ‖p‖ (InnerProductGeometry.angle w p) := by
  let t := InnerProductGeometry.angle w p
  have he : ‖p‖ * cos t = inner ℝ w p := by
    rw [mul_comm,← cos_angle_mul_norm_mul_norm,hu,one_mul]
  refine ⟨he.symm ▸ hw.dot hn hp,?_⟩
  let d := w 0 * p 1 - w 1 * p 0
  have hd : d / sin (π/n) ∈ ground n := by
    have h := (Unfolding.sin_pos hn).ne'
    convert! (ground n).div_mem ((ground n).sub_mem
      ((ground n).mul_mem hw.1 hp.2) ((ground n).mul_mem hw.2 hp.1))
      (sin_sq_mem (cos_mem n)) using 1
    unfold d
    field_simp
  have hi : (inner ℝ w p)^2 + d^2 = ‖w‖^2 * ‖p‖^2 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,
      EuclideanSpace.real_norm_sq_eq,d]
    ring
  rw [hu,one_pow,one_mul,← he] at hi
  have hs : (‖p‖ * sin t)^2 = d^2 := by
    rw [mul_pow] at hi ⊢
    linear_combination ‖p‖^2 * sin_sq_add_cos_sq t - hi
  change ‖p‖ * sin t / sin (π/n) ∈ _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rwa [h]
  rw [h,neg_div]
  exact (ground n).neg_mem hd

end Polygon.Transfer.Shear
