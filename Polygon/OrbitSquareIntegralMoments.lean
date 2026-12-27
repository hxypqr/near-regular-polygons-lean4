import Polygon.OrbitSquareIntegralBase

/-! Boundary identities for the weighted sine moments. Two auxiliary
functions have derivatives proportional to the target product and
to its primitive, respectively. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
variable {m n i j : ℕ}

@[fun_prop] lemma slope_cont (m : ℕ) : Continuous (slope m) := by unfold slope; fun_prop
@[fun_prop] lemma center_cont : Continuous center := by unfold center; fun_prop
attribute [local fun_prop] wave_cont

lemma integral_boundary {g f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, HasDerivAt g (f x) x) :
    (∫ x in Icc (0:ℝ) 1, f x) = g 1 - g 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hf.intervalIntegrable _ _)

lemma integral_pair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in Icc (0:ℝ) 1, f x + g x) =
      (∫ x in Icc (0:ℝ) 1, f x) + ∫ x in Icc (0:ℝ) 1, g x :=
  integral_add hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc

lemma wave_zero : wave m 0 = 0 := by simp [wave]
lemma wave_one : wave m 1 = 0 := by simp [wave]
lemma slope_zero : slope m 0 = freq m := by simp [slope]
lemma slope_one : slope m 1 = freq m * (-1)^m := by
  simp [slope, freq, Real.cos_nat_mul_pi]

def sc (m i : ℕ) := ∫ x in Icc (0:ℝ) 1, slope m x * wave i x
def xsc (m i : ℕ) := ∫ x in Icc (0:ℝ) 1, center x * (slope m x * wave i x)
def xss (m i : ℕ) := ∫ x in Icc (0:ℝ) 1, center x * (wave m x * wave i x)
def xxsc (m i : ℕ) := ∫ x in Icc (0:ℝ) 1, center x^2 * (slope m x * wave i x)

def flux (m i : ℕ) (x : ℝ) :=
  slope m x * slope i x + freq m^2 * (wave m x * wave i x)

def auxFlux (m i : ℕ) (x : ℝ) :=
  (freq m^2 + freq i^2) * (slope m x * wave i x) -
    2 * freq m^2 * (wave m x * slope i x)

lemma flux_deriv (m i : ℕ) (x : ℝ) :
    HasDerivAt (flux m i) (-(gap m i)*(slope m x * wave i x)) x := by
  convert! ((slope_deriv m x).fun_mul (slope_deriv i x)).fun_add
    (((wave_deriv m x).fun_mul (wave_deriv i x)).const_mul (freq m^2)) using 1
  unfold gap
  ring

lemma auxFlux_deriv (m i : ℕ) (x : ℝ) :
    HasDerivAt (auxFlux m i) (gap m i * flux m i x) x := by
  convert! (((slope_deriv m x).fun_mul (wave_deriv i x)).const_mul
    (freq m^2 + freq i^2)).fun_sub
    (((wave_deriv m x).fun_mul (slope_deriv i x)).const_mul
      (2*freq m^2)) using 1
  unfold gap flux
  ring

lemma flux_sc (m i : ℕ) :
    -(gap m i) * sc m i = freq m * freq i * ((-1)^(m+i)-1) := by
  unfold sc
  rw [← integral_const_mul, integral_boundary (by fun_prop) (flux_deriv m i)]
  simp only [flux, wave_one, wave_zero, slope_one, slope_zero, pow_add]
  ring

lemma flux_xsc (m i : ℕ) :
    gap m i * xsc m i = -(freq m * freq i) * ((-1)^(m+i)+1)/2 ∨ i=m := by
  by_cases h : i = m
  · exact Or.inr h
  left
  have hd (x : ℝ) :
      HasDerivAt (fun t => auxFlux m i t - gap m i * (center t * flux m i t))
        (gap m i^2 * (center x * (slope m x * wave i x))) x := by
    convert! (auxFlux_deriv m i x).fun_sub (((center_deriv x).fun_mul
      (flux_deriv m i x)).const_mul (gap m i)) using 1
    ring
  have hg := integral_boundary (by fun_prop) hd
  rw [integral_const_mul] at hg
  simp only [auxFlux, flux, center, wave_one, wave_zero, slope_one, slope_zero] at hg
  apply mul_left_cancel₀ (gap_ne h)
  unfold xsc center
  rw [pow_add]
  linear_combination hg

lemma flux_xss (m i : ℕ) :
    gap m i * xss m i + 2 * sc m i = 0 := by
  have hd (x : ℝ) :
      HasDerivAt (fun t => center t * (slope m t * wave i t - wave m t * slope i t)
        + wave m t * wave i t)
        (gap m i * (center x * (wave m x * wave i x)) + 2 * (slope m x * wave i x)) x := by
    convert! ((center_deriv x).fun_mul (((slope_deriv m x).fun_mul (wave_deriv i x)).fun_sub
      ((wave_deriv m x).fun_mul (slope_deriv i x)))).fun_add
      ((wave_deriv m x).fun_mul (wave_deriv i x)) using 1
    unfold gap
    ring
  unfold xss sc
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_pair (by fun_prop) (by fun_prop), integral_boundary (by fun_prop) hd]
  simp [wave_one, wave_zero]

lemma flux_xxsc (m i : ℕ) :
    gap m i^2 * xxsc m i + 2 * (freq i^2 + 3*freq m^2) * sc m i =
      gap m i^2 * sc m i / 4 := by
  have hd (x : ℝ) :
      HasDerivAt (fun t => 2 * (center t * auxFlux m i t) -
        gap m i * (center t^2 * flux m i t) + 4 * freq m^2 * (wave m t * wave i t))
        (gap m i^2 * (center x^2 * (slope m x * wave i x)) +
          2 * (freq i^2 + 3*freq m^2) * (slope m x * wave i x)) x := by
    convert! ((((center_deriv x).fun_mul (auxFlux_deriv m i x)).const_mul 2).fun_sub
      ((((center_deriv x).pow 2).fun_mul (flux_deriv m i x)).const_mul (gap m i))).fun_add
      (((wave_deriv m x).fun_mul (wave_deriv i x)).const_mul (4*freq m^2)) using 1
    unfold auxFlux
    rw [Pi.pow_apply]
    ring
  have hs := flux_sc m i
  unfold sc at hs
  unfold xxsc sc
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_pair (by fun_prop) (by fun_prop), integral_boundary (by fun_prop) hd]
  simp only [auxFlux, flux, center, wave_one, wave_zero, slope_one, slope_zero, pow_add] at hs ⊢
  linear_combination (gap m i / 4) * hs

end Polygon.Square.Sine
