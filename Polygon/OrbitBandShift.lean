import Polygon.OrbitBandPhysical
import Polygon.OrbitCyclicWrap

/-! # Avoiding diffraction poles along one varying edge

A nonzero angular speed suffices. No condition is imposed on the
angle at the center of the punctured interval.
-/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Set Filter Topology OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r : ℕ} [NeZero n] [NeZero r]

def step (n : ℕ) : ℝ := 2*π/n

theorem step_pos (n : ℕ) [NeZero n] : 0 < step n := by
  have hn : 0 < n := NeZero.pos _
  unfold step
  positivity

omit [NeZero n] in
theorem cone_avoid (h₅ : 5 ≤ n) (a b : ℝ) (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), coneDen n (b+a*t) ≠ 0 := by
  have h : AnalyticOnNhd ℝ (fun t : ℝ => b+a*t) univ :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
  have hu : ∃ t : ℝ, coneDen n (b+a*t) ≠ 0 := by
    by_contra! he
    have hp := (wedge_pos h₅).ne'
    have h₁ := he (-b/a)
    have h₂ := he ((wedge n-b)/a)
    rw [mul_div_cancel₀ _ ha,add_neg_cancel] at h₁
    rw [mul_div_cancel₀ _ ha,add_sub_cancel] at h₂
    simp only [coneDen,mul_zero,zero_div,cos_zero,mul_div_cancel_right₀ _ hp,cos_pi] at h₁ h₂
    linarith
  obtain ⟨u,hu⟩ := hu
  exact punctured_ne_of_regular (u := u) (coneDen_analytic n h) hu

omit [NeZero n] in
theorem pair_avoid (h₅ : 5 ≤ n) (x y a b : ℝ) (hm : a-b ≠ 0) (hp : a+b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), SafeJoint n (x+a*t) (y+b*t) := by
  filter_upwards [cone_avoid h₅ _ (x-y) hm,cone_avoid h₅ _ (x+y) hp] with t ht ht'
  exact ⟨by rwa [show x+a*t-(y+b*t) = x-y+(a-b)*t by ring],
         by rwa [show x+a*t+(y+b*t) = x+y+(a+b)*t by ring]⟩

def shift (n : ℕ) (p : Fin m → ℝ) (i : Fin m) (t : ℝ) (j : Fin m) :=
  p j + (if j = i then step n else 0) * t

@[simp] lemma shift_zero (n : ℕ) (p : Fin m → ℝ) (i : Fin m) : shift n p i 0 = p := by
  funext j
  simp [shift]

lemma arg_shift (c f v : Bool) (p z : ℝ) :
    step n * xArg n c f v (units n (p+z)) = step n * xArg n c f v (units n p) + z ∧
    step n * yArg n c f v (units n (p+z)) = step n * yArg n c f v (units n p) + z := by
  have hs := (step_pos n).ne'
  have hu : units n (p+z) = units n p + z/step n := add_div _ _ _
  rw [hu]
  have he := mul_div_cancel₀ z hs
  constructor <;> simp only [xArg,yArg,depart,arrive] <;> split_ifs <;> linear_combination he

end Polygon.Transfer.Shear
