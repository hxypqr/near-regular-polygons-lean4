import Polygon.OrbitSquareSine

/-! Elementary one-dimensional derivatives and trigonometric squares
for the perturbation of the unit square. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
variable {m n i j : ℕ}

lemma sin_square (hm : 0 < m) :
    (∫ x in Icc (0:ℝ) 1, sin (m * π * x)^2) = 1/2 := by
  simpa only [sq, wave, if_true] using orthogonal_Icc hm hm

lemma cos_square (hm : 0 < m) :
    (∫ x in Icc (0:ℝ) 1, cos (m * π * x)^2) = 1/2 := by
  have hi : IntegrableOn (fun x : ℝ => sin (m * π * x)^2) (Icc (0:ℝ) 1) :=
    (show Continuous (fun x : ℝ => sin (m * π * x)^2) by fun_prop).continuousOn.integrableOn_Icc
  have he (x : ℝ) := eq_sub_of_add_eq' (sin_sq_add_cos_sq (m * π * x))
  simp_rw [he]
  rw [integral_sub (integrable_const _) hi, sin_square hm]
  norm_num [Real.volume_Icc, Measure.real_def]

def center (x : ℝ) := x - 1/2
def freq (m : ℕ) := (m:ℝ) * π
def slope (m : ℕ) (x : ℝ) := freq m * cos (freq m * x)
def gap (m i : ℕ) := freq i ^ 2 - freq m ^ 2

lemma center_deriv (x : ℝ) : HasDerivAt center 1 x :=
  (hasDerivAt_id' x).sub_const _

lemma wave_deriv (m : ℕ) (x : ℝ) : HasDerivAt (wave m) (slope m x) x := by
  convert! ((hasDerivAt_id' x).const_mul (freq m)).sin using 1
  unfold slope
  ring

lemma slope_deriv (m : ℕ) (x : ℝ) : HasDerivAt (slope m) (-(freq m)^2 * wave m x) x := by
  convert! (((hasDerivAt_id' x).const_mul (freq m)).cos.const_mul (freq m)) using 1
  unfold wave freq
  ring

lemma gap_ne (hne : i ≠ m) : gap m i ≠ 0 := by
  have hne' : (i:ℝ) ≠ (m:ℝ) := by exact_mod_cast hne
  rw [gap, sub_ne_zero]
  intro h
  have he := (sq_eq_sq₀ (show 0 ≤ freq i by unfold freq; positivity)
    (show 0 ≤ freq m by unfold freq; positivity)).mp h
  exact hne' (mul_right_cancel₀ pi_ne_zero he)

end Polygon.Square.Sine
