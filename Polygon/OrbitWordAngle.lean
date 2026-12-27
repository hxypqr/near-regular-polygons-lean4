import Polygon.OrbitSmoothUnfold

/-! # Angular diffraction weights on a regular polygon

Both outgoing rays at a joint are measured from the same side. The
normalization is the scalar one for the kernel on the doubled wedge. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset OrbitMark OrbitMark.Closing

def wedge (n : ℕ) := π - 2*π/n
def cone (n : ℕ) (x : ℝ) :=
  sin (π^2 / wedge n) / (2*wedge n * (cos (π^2 / wedge n) - cos (π*x / wedge n)))
def diffraction (n : ℕ) (x y : ℝ) := cone n (x-y) - cone n (x+y)

structure StrictJoint (n : ℕ) (x y : ℝ) : Prop where
  left : x ∈ Set.Ioo (0:ℝ) (wedge n)
  right : y ∈ Set.Ioo (0:ℝ) (wedge n)
  same : cos (π^2 / wedge n) ≠ cos (π*(x-y) / wedge n)
  opposite : cos (π^2 / wedge n) ≠ cos (π*(x+y) / wedge n)

variable {n : ℕ} {x y : ℝ}

lemma wedge_pos (hn : 5 ≤ n) : 0 < wedge n := by
  have h : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr
    ((mul_lt_mul_of_pos_right h pi_pos).trans_eq (mul_comm _ _)))

lemma double_angle (hn : 5 ≤ n) : π^2 / wedge n = beta n + π := by
  have hp := wedge_pos hn
  have h : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h₁ : (n:ℝ) - 2 ≠ 0 := (sub_pos.mpr h).ne'
  rw [div_eq_iff hp.ne',beta,M,wedge]
  field_simp
  ring

lemma scaled_angle (hn : 5 ≤ n) (x : ℝ) :
    π * (2*π/n*x) / wedge n = beta n * x := by
  have h : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h₁ : (n:ℝ) - 2 ≠ 0 := (sub_pos.mpr h).ne'
  rw [div_eq_iff (wedge_pos hn).ne',beta,M,wedge]
  field_simp

theorem diffraction_pole (hn : 5 ≤ n) (x y : ℝ) :
    diffraction n (2*π/n*x) (2*π/n*y) =
      -Wave.Pole.weight (beta n) (Closing.amplitude n) x y := by
  rw [diffraction,← mul_sub,← mul_add,cone,cone,double_angle hn,
    scaled_angle hn,scaled_angle hn,sin_add_pi,cos_add_pi,
    Wave.Pole.weight,Closing.amplitude]
  unfold wedge
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma StrictJoint.sine (hx : x ∈ Set.Ioo (0:ℝ) (wedge n)) : 0 < sin (π*x / wedge n) := by
  have h := hx.1.trans hx.2
  exact sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos hx.1) h)
    ((div_lt_iff₀ h).mpr (mul_lt_mul_of_pos_left hx.2 pi_pos))

theorem StrictJoint.formula (hn : 5 ≤ n) (h : StrictJoint n x y) :
    diffraction n x y =
      sin (π^2 / wedge n) * sin (π*x / wedge n) * sin (π*y / wedge n) /
        (wedge n * (cos (π^2 / wedge n) - cos (π*(x-y) / wedge n)) *
          (cos (π^2 / wedge n) - cos (π*(x+y) / wedge n))) := by
  have h₁ := sub_ne_zero.mpr h.same
  have h₂ := sub_ne_zero.mpr h.opposite
  have h₃ := (wedge_pos hn).ne'
  rw [diffraction,cone,cone]
  field_simp
  rw [mul_sub π,mul_add π,sub_div,add_div,cos_sub,cos_add]
  ring

theorem StrictJoint.nonzero (hn : 5 ≤ n) (h : StrictJoint n x y) :
    diffraction n x y ≠ 0 := by
  have hs : sin (π^2 / wedge n) ≠ 0 := by
    rw [double_angle hn,sin_add_pi]
    exact neg_ne_zero.mpr (beta_spec hn).2.2
  rw [h.formula hn]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hs (sine h.left).ne') (sine h.right).ne')
    (mul_ne_zero (mul_ne_zero (wedge_pos hn).ne' (sub_ne_zero.mpr h.same))
      (sub_ne_zero.mpr h.opposite))

end Transfer
end Polygon
