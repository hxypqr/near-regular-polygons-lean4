import Polygon.OrbitSquareIntegralSplit
import Polygon.OrbitSquareIntegralCoeff

/-! Actual rotated-square integrals for the first-order coefficients.
The strong expression for r is given also in coordinates as the
indicated combination of second partial derivatives. -/
noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical MeasureTheory Set Filter Real
open Sine hiding wave
open scoped RealInnerProductSpace
attribute [local fun_prop] Sine.wave_cont
variable {R : Body} {m n i j : ℕ}

def source (m n : ℕ) (p : Plane) : ℝ :=
  4 * (center (Y p) * (-(freq m)^2 * wave m n p) +
    center (X p) * (2 * Sine.slope m (X p) * Sine.slope n (Y p)))

lemma source_cont (m n : ℕ) : Continuous (source m n) := by
  have hx : Continuous X :=
    (Tangential.face (π/4)).continuous_of_finiteDimensional.add continuous_const
  have hy : Continuous Y :=
    (CornerRate.tangent (π/4)).continuous_of_finiteDimensional.add continuous_const
  unfold source wave
  fun_prop

theorem source_memLp (R : Body) (m n : ℕ) :
    MemLp (source m n) 2 (volume.restrict R.pts) := by
  haveI : IsFiniteMeasure (volume.restrict R.pts) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact R.compact.measure_lt_top⟩
  obtain ⟨C,hC⟩ := R.compact.exists_bound_of_continuousOn (source_cont m n).continuousOn
  exact MemLp.of_bound (source_cont m n).aestronglyMeasurable C
    ((ae_restrict_mem R.compact.measurableSet).mono hC)

lemma source_formula (m n : ℕ) (p : Plane) :
    source m n p = 4 * (center (Y p) *
      deriv (fun x => deriv (fun t => tensor m n (t, Y p)) x) (X p) +
      center (X p) * deriv (fun y => deriv (fun t => tensor m n (t, y)) (X p)) (Y p)) := by
  have hx (y x : ℝ) : deriv (fun t => tensor m n (t, y)) x =
      2 * Sine.slope m x * Sine.wave n y :=
    (((wave_deriv m x).const_mul 2).mul_const (Sine.wave n y)).deriv
  have hxx : deriv (fun x => 2 * Sine.slope m x * Sine.wave n (Y p)) (X p) =
      2 * (-(freq m)^2 * Sine.wave m (X p)) * Sine.wave n (Y p) :=
    (((slope_deriv m (X p)).const_mul 2).mul_const (Sine.wave n (Y p))).deriv
  have hxy : deriv (fun y => 2 * Sine.slope m (X p) * Sine.wave n y) (Y p) =
      2 * Sine.slope m (X p) * Sine.slope n (Y p) :=
    ((wave_deriv n (Y p)).const_mul (2 * Sine.slope m (X p))).deriv
  simp_rw [hx, hxx, hxy]
  unfold source wave Sine.wave
  ring

theorem source_wave (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (hi : 0 < i) (j : ℕ) :
    (∫ p in R.pts, source m n p * wave i j p) = firstVariation m n i j := by
  have hs := split_sum hR (f := fun p => source m n p * wave i j p)
    (fun x => 16 * (-(freq m)^2) * (Sine.wave m x * Sine.wave i x))
    (fun y => center y * (Sine.wave n y * Sine.wave j y))
    (fun x => 16 * (center x * (Sine.slope m x * Sine.wave i x)))
    (fun y => Sine.slope n y * Sine.wave j y) (by
      filter_upwards with p
      unfold source wave Sine.wave
      ring)
  rw [hs, integral_const_mul, integral_const_mul, orthogonal_Icc hm hi,
    ← first_formula hm hn]
  unfold xss xsc sc
  ring

theorem source_mode (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (k : Mode) :
    (∫ p in R.pts, source m n p * embed R (mode hR (k.1+1) (k.2+1)) p) = modeCoeff m n k := by
  unfold modeCoeff
  rw [← source_wave hR hm hn (Nat.succ_pos k.1)]
  apply integral_congr_ae
  filter_upwards [(mode_embed hR (k.1+1) (k.2+1)).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem R.compact.measurableSet] with p hp hp'
  rw [hp, indicator_of_mem hp']

def shearTerm (v w : H R) :=
  -(∫ p in R.pts, dx v p * dy w p + dy v p * dx w p)

lemma shear_integral (hR : Regular 4 R) (m n : ℕ) :
    shearTerm (mode hR m n) (mode hR n m) =
      -(4 * sc m n * sc m n + 4 * sc n m * sc n m) := by
  let v := mode hR m n
  let w := mode hR n m
  have hs := split_sum hR (f := fun p => dx v p * dy w p + dy v p * dx w p)
    (fun x => 4 * (Sine.slope m x * Sine.wave n x))
    (fun y => Sine.slope m y * Sine.wave n y)
    (fun x => 4 * (Sine.slope n x * Sine.wave m x))
    (fun y => Sine.slope n y * Sine.wave m y) (by
      filter_upwards [mode_dx hR m n, mode_dy hR m n, mode_dx hR n m, mode_dy hR n m]
        with p h₁ h₂ h₃ h₄
      unfold v w
      rw [h₁,h₂,h₃,h₄]
      unfold Sine.slope Sine.wave freq
      ring)
  rw [integral_const_mul, integral_const_mul] at hs
  exact congrArg Neg.neg hs

theorem D₀ (hR : Regular 4 R) (ho : Odd (m+n)) :
    shearTerm (mode hR m n) (mode hR n m) = off m n := by
  have hn : n%2 ≠ m%2 := by rw [Nat.odd_iff] at ho; omega
  have he := diff_ne (show n ≠ m by omega)
  rw [shear_integral hR, sc_explicit hn, sc_explicit (Ne.symm hn), off,
    show (m:ℝ)^2-n^2 = -((n:ℝ)^2-m^2) by ring]
  field_simp
  ring

end Polygon.Square.Domain
