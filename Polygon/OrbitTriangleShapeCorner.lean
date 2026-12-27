import Polygon.OrbitTriangleShapeTilt
import Polygon.TailArcAngle

/-! The triangle angle coefficient on the trace-free isosceles arc.
After cancellation of the linear terms the variation factors as the
square of the tilt times a rational function of the tilt. -/

noncomputable section
namespace Polygon.Triangle.Shape
open Real Filter Topology Set Tail.Fan
open scoped ContDiff

def squareTilt : ℝ → ℝ := tau * tau

lemma squareTilt_smooth : ContDiffAt ℝ ∞ squareTilt 0 := tau_smooth.mul tau_smooth

@[simp] lemma squareTilt_zero : squareTilt 0 = 0 := by simp [squareTilt]

lemma squareTilt_first : deriv squareTilt 0 = 0 := by
  simpa only [squareTilt, tau_zero, mul_zero, zero_mul, add_zero] using
    (tau_first.mul tau_first).deriv

lemma squareTilt_second : iteratedDeriv 2 squareTilt 0 = 3/2 := by
  have ht : ContDiffAt ℝ 2 tau 0 := tau_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [squareTilt, iteratedDeriv_mul (n := 2) ht ht]
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_one, tau_first.deriv]
  nlinarith [sqrt3_sq]

lemma squareTilt_third : iteratedDeriv 3 squareTilt 0 = -(9/2) := by
  have ht : ContDiffAt ℝ 3 tau 0 := tau_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [squareTilt, iteratedDeriv_mul (n := 3) ht ht]
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_one, tau_first.deriv, tau_second]
  nlinarith [sqrt3_sq]

private lemma angle_rational (a : ℝ) (h₁ : π/3+a ≠ 0) (h₂ : π/3-2*a ≠ 0) :
    (Angles.ratio (2*π/3-a) - 1 / Angles.ratio (2*π/3-a)) / 24 +
    (Angles.ratio (2*π/3-a) - 1 / Angles.ratio (2*π/3-a)) / 24 +
    (Angles.ratio (2*π/3+2*a) - 1 / Angles.ratio (2*π/3+2*a)) / 24 =
      1/3 + (3/4) / ((π/3+a)*(π/3-2*a)) * (a*a) := by
  have he : 1 - (2*π/3-a)/π = (π/3+a)/π := by field_simp; ring
  have he' : 1 - (2*π/3+2*a)/π = (π/3-2*a)/π := by field_simp; ring
  simp only [Angles.ratio, he, he', one_div, inv_div]
  generalize hb : π/3+a = b at h₁ ⊢
  generalize hc : π/3-2*a = c at h₂ ⊢
  field_simp
  rw [← hb, ← hc]
  ring

def cornerArc : ℝ → ℝ := (fun _ => 1/3) + angleFactor * squareTilt

lemma angle_formula :
    (fun s : ℝ => angleCoeff (s • shear)) =ᶠ[𝓝 0] cornerArc := by
  have ht := tau_smooth.continuousAt.tendsto
  rw [tau_zero] at ht
  have h₁ := (ht.const_add (π/3)).eventually_ne (show π/3+0 ≠ 0 by positivity)
  have h₂ := ((ht.const_mul 2).const_sub (π/3)).eventually_ne
    (show π/3-2*0 ≠ 0 by rw [mul_zero, sub_zero]; positivity)
  filter_upwards [h₁, h₂] with s hs hs'
  rw [angleCoeff, Fin.sum_univ_three, delta0, delta1, delta2]
  exact angle_rational (tau s) hs hs'

lemma angle_wave (k : ℕ) :
    Wave.coeff (fun s : ℝ => angleCoeff (s • shear)) k =
      iteratedDeriv k cornerArc 0 / k.factorial := by
  have h : ContDiffAt ℝ ∞ cornerArc 0 :=
    contDiffAt_const.add (angleFactor_smooth.mul squareTilt_smooth)
  rw [Wave.coeff, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((h.congr_of_eventuallyEq angle_formula).of_le (WithTop.coe_le_coe.mpr le_top))
    (left_mem_Icc.mpr zero_le_one), angle_formula.iteratedDeriv_eq]

lemma cornerArc_jet (k : ℕ) (hk : 0 < k) :
    iteratedDeriv k cornerArc 0 = ∑ i ∈ Finset.range (k + 1),
      k.choose i * iteratedDeriv i angleFactor 0 * iteratedDeriv (k-i) squareTilt 0 := by
  have hA := angleFactor_smooth.of_le (m := k) (WithTop.coe_le_coe.mpr le_top)
  have hB := squareTilt_smooth.of_le (m := k) (WithTop.coe_le_coe.mpr le_top)
  have hm : ContDiffAt ℝ k (angleFactor * squareTilt) 0 := hA.mul hB
  rw [cornerArc, iteratedDeriv_add contDiffAt_const hm, iteratedDeriv_const,
    if_neg hk.ne', zero_add, iteratedDeriv_mul hA hB]

theorem angle_coeff23 :
    Wave.coeff (fun s : ℝ => angleCoeff (s • shear)) 2 = 81/(16*π^2) ∧
    Wave.coeff (fun s : ℝ => angleCoeff (s • shear)) 3 =
      81/(16*π^2) * (3*√3/(2*π)-1) := by
  rw [angle_wave, angle_wave, cornerArc_jet 2 (by decide), cornerArc_jet 3 (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_one, squareTilt_first,
    squareTilt_second, squareTilt_third, angleFactor_zero, angleFactor_deriv]
  constructor <;> field_simp <;> ring

end Polygon.Triangle.Shape
