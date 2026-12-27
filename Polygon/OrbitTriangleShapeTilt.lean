import Polygon.OrbitTriangleShapeJets

/-! The two derivatives of the normal tilt, and the first derivative
of the rational factor in the angle coefficient. -/

noncomputable section
namespace Polygon.Triangle.Shape
open Real Filter Topology
open scoped ContDiff

@[simp] lemma tau_zero : tau 0 = 0 := by simp [tau]

lemma tau_smooth : ContDiffAt ℝ ∞ tau 0 := by
  have h : ContDiffAt ℝ ∞ (fun s : ℝ => √3 * s / (2+s)) 0 := by
    fun_prop (disch := norm_num)
  exact (Real.contDiff_arctan (n := ∞)).contDiffAt.comp 0 h

lemma tau_deriv :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt tau (√3 / (2 * (1+s+s^2))) s := by
  filter_upwards [lt_mem_nhds (show (-2:ℝ) < 0 by norm_num)] with s hs
  have hh : 0 < 2+s := by linarith
  have h := (((hasDerivAt_id' s).const_mul √3).fun_div
    ((hasDerivAt_const s (2:ℝ)).fun_add (hasDerivAt_id' s)) hh.ne').arctan
  have hp := radicand_pos s
  convert h using 1 <;> try rfl
  have he : 1 + (√3*s / (2+s))^2 = (4*(1+s+s^2)) / (2+s)^2 := by
    rw [div_pow, mul_pow, sqrt3_sq]
    field_simp
    ring
  rw [he]
  field_simp
  ring

lemma tau_first : HasDerivAt tau (√3/2) 0 := by
  simpa using tau_deriv.self_of_nhds

lemma tau_second : iteratedDeriv 2 tau 0 = -(√3/2) := by
  have hd : deriv tau =ᶠ[𝓝 0] (fun s => √3 / (2 * (1+s+s^2))) :=
    tau_deriv.mono fun _ hs => hs.deriv
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_one]
  have hp : HasDerivAt (fun t => 1+t+t^2) 1 (0:ℝ) := by
    simpa using (((hasDerivAt_const 0 (1 : ℝ)).fun_add (hasDerivAt_id' (0:ℝ))).fun_add
      ((hasDerivAt_id' (0:ℝ)).pow 2))
  rw [((hasDerivAt_const 0 √3).fun_div (hp.const_mul 2) (by norm_num)).deriv]
  ring

def angleFactor (s : ℝ) := (3/4) / ((π/3+tau s) * (π/3-2*tau s))

lemma angleFactor_smooth : ContDiffAt ℝ ∞ angleFactor 0 := by
  unfold angleFactor
  have ht := tau_smooth
  fun_prop (disch := simp only [tau_zero, mul_zero, sub_zero, add_zero]; positivity)

lemma angleFactor_zero : angleFactor 0 = 27 / (4*π^2) := by
  simp only [angleFactor, tau_zero]
  field_simp
  ring

lemma angleFactor_deriv : deriv angleFactor 0 = 81*√3 / (8*π^3) := by
  have h₁ := (hasDerivAt_const 0 (π/3)).fun_add tau_first
  have h₂ := (hasDerivAt_const 0 (π/3)).fun_sub (tau_first.const_mul 2)
  have he := ((hasDerivAt_const 0 ((3:ℝ)/4)).fun_div (h₁.fun_mul h₂)
    (by simp only [tau_zero, mul_zero, sub_zero, add_zero]; positivity)).deriv
  unfold angleFactor
  rw [he]
  simp only [tau_zero, mul_zero, sub_zero, add_zero, zero_mul]
  field_simp
  ring

end Polygon.Triangle.Shape
