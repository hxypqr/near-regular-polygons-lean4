import Polygon.CapacityCost

/-! Lower bounds on Dirichlet energy in a removed corner from the
normalized corner expansion of the positive first eigenfunction. -/
noncomputable section
namespace Polygon.Capacity
open Metric Real MeasureTheory Filter
open scoped Topology

/-- Unit vector arising from the polar gradient of r^ν sin(νθ). -/
def angular (θ : ℝ) : Plane := !₂[sin θ,cos θ]

lemma angular_unit (θ : ℝ) : ‖angular θ‖ = 1 := by
  have h : ‖angular θ‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    exact sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (angular θ)]

/-- G is the regular factor after removing the singular radial and
angular powers. The identity is the gradient product rule written in a
polar orthonormal frame. -/
def polarGradient (ν r θ G : ℝ) (dG : Plane) : Plane :=
  r^(ν-1) • ((ν*G) • angular (ν*θ) + (r*sin (ν*θ)) • dG)

theorem polar_lower {ν r θ G c M : ℝ} {dG : Plane}
    (hν : 1 ≤ ν) (hr : 0 < r) (hc : 0 < c)
    (hg : c - M*r ≤ G) (hd : ‖dG‖ ≤ M) (hs : M*r ≤ c/4) :
    (c/2) * r^(ν-1) ≤ ‖polarGradient ν r θ G dG‖ := by
  have hg' : 0 ≤ G := by linarith
  have h₁ : ‖(ν*G) • angular (ν*θ)‖ = ν*G := by
    rw [norm_smul,angular_unit,mul_one,Real.norm_of_nonneg (by positivity)]
  have h₂ : ‖(r*sin (ν*θ)) • dG‖ ≤ r*M := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
    exact mul_le_mul (mul_le_of_le_one_right hr.le (abs_sin_le_one _)) hd
      (norm_nonneg _) hr.le
  rw [polarGradient,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (norm_sub_le_norm_add _ _)
  rw [h₁]
  nlinarith

lemma polar_area_lower {ν r θ G c M : ℝ} {dG : Plane}
    (hν : 1 ≤ ν) (hr : 0 < r) (hc : 0 < c)
    (hg : c - M*r ≤ G) (hd : ‖dG‖ ≤ M) (hs : M*r ≤ c/4) :
    (c/2)^2 * r^(2*ν-1) ≤ r * ‖polarGradient ν r θ G dG‖^2 := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (polar_lower (θ := θ) hν hr hc hg hd hs) 2) hr.le)
  rw [mul_pow,← rpow_mul_natCast hr.le,show 2*ν-1 = 1+(ν-1)*(2:ℕ) by norm_num; ring,
    rpow_add hr,rpow_one]
  ring

/-- Uniform first-order remainder bounds and the polar change of
variables in the part of a sector contained in the removed set. -/
structure Corner (ν c M ρ : ℝ) where
  G : ℝ → ℝ → ℝ
  dG : ℝ → ℝ → Plane
  first : ℝ
  first_pos : c ≤ first
  remainder : ∀ r ∈ Set.Ioo 0 ρ, ∀ θ ∈ Set.Ioo 0 (π/ν), |G r θ - first| ≤ M*r
  derivative : ∀ r ∈ Set.Ioo 0 ρ, ∀ θ ∈ Set.Ioo 0 (π/ν), ‖dG r θ‖ ≤ M

namespace Corner
variable {ν c M ρ : ℝ} (F : Corner ν c M ρ)

def density (r θ : ℝ) := r * ‖polarGradient ν r θ (F.G r θ) (F.dG r θ)‖^2

def energy (h : ℝ) := ∫ r in (0:ℝ)..h, ∫ θ in (0:ℝ)..(π/ν), F.density r θ

theorem lower {p h : ℝ} (hν : 1 ≤ ν) (hp : 2*ν ≤ p)
    (hc : 0 < c) (hm : 0 ≤ M) (hh : 0 < h) (hr : h ≤ ρ) (hs : M*h ≤ c/4)
    (hi : ∀ r ∈ Set.Ioo 0 h, IntervalIntegrable (F.density r) volume 0 (π/ν))
    (ho : IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(π/ν), F.density r θ) volume 0 h) :
    (π/p * (c/2)^2) * (∫ r in (0:ℝ)..h, r^(2*ν-1)) ≤ F.energy h := by
  have hν' : 0 < ν := by linarith
  have hp' : 0 < p := by linarith
  have hc' : Continuous (fun r : ℝ => π/p * (c/2)^2 * r^(2*ν-1)) := by
    fun_prop (disch := first | positivity | linarith)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hh.le (hc'.intervalIntegrable _ _) ho ?_
  intro r hri
  have hri' : r ∈ Set.Ioo 0 ρ := ⟨hri.1,hri.2.trans_le hr⟩
  have ht (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (π/ν)) : (c/2)^2 * r^(2*ν-1) ≤ F.density r θ :=
    polar_area_lower hν hri.1 hc (by
      linarith [F.first_pos,(abs_le.mp (F.remainder r hri' θ hθ)).1])
      (F.derivative r hri' θ hθ) ((mul_le_mul_of_nonneg_left hri.2.le hm).trans hs)
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo
    (show 0 ≤ π/ν by positivity) intervalIntegrable_const (hi r hri) ht)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left pi_pos.le hν' (by linarith))
      (sq_nonneg _)) (by have := hri.1; positivity)

end Corner
end Polygon.Capacity
