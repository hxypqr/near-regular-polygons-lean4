import Polygon.OrbitSquareIntegralSplit
import Polygon.OrbitSquareIntegralSecond
import Polygon.OrbitSquareIntegralCoeff
import Polygon.SquareTail

/-! The direct second-order energy on the diagonal of the doublet,
and the mixed off-diagonal coefficient. -/

noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical MeasureTheory Set Filter Real
open Sine hiding wave
open scoped RealInnerProductSpace
attribute [local fun_prop] Sine.wave_cont
variable {R : Body} {m n i j : ℕ}

def weight (p : Plane) := 4 * (center (X p)^2 + center (Y p)^2)

def direct (u v : ℝ) (F G : H R) :=
  ∫ p in R.pts, weight p *
    ((u*dx F p + v*dy F p) * (u*dx G p + v*dy G p))

def mixed (F G : H R) :=
  ∫ p in R.pts, weight p * (dx F p * dy G p + dy F p * dx G p)

lemma weighted_pair (hR : Regular 4 R) {f : Plane → ℝ} (A B : ℝ → ℝ)
    (he : ∀ᵐ p ∂volume.restrict R.pts, f p = 4 * (A (X p) * B (Y p)))
    (hA : Continuous A := by fun_prop) (hB : Continuous B := by fun_prop) :
    IntegrableOn (fun p => weight p * f p) R.pts ∧
    (∫ p in R.pts, weight p * f p) =
      16 * ((∫ x in Icc (0:ℝ) 1, center x^2 * A x) * (∫ y in Icc (0:ℝ) 1, B y) +
        (∫ x in Icc (0:ℝ) 1, A x) * (∫ y in Icc (0:ℝ) 1, center y^2 * B y)) := by
  constructor
  · have hx : Continuous X :=
      (Tangential.face (π/4)).continuous_of_finiteDimensional.add continuous_const
    have hy : Continuous Y :=
      (CornerRate.tangent (π/4)).continuous_of_finiteDimensional.add continuous_const
    have hc : Continuous (fun p => weight p * (4 * (A (X p) * B (Y p)))) := by
      unfold weight
      fun_prop
    apply (hc.continuousOn.integrableOn_compact R.compact (μ := volume)).congr
    filter_upwards [he] with p hp
    rw [hp]
  have hs := split_sum hR (f := fun p => weight p * f p)
    (fun x => 16 * (center x^2 * A x)) B
    (fun x => 16 * A x) (fun x => center x^2 * B x) (by
      filter_upwards [he] with p hp
      rw [hp, weight]
      ring)
  rw [hs, integral_const_mul, integral_const_mul]
  ring

theorem direct_x (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    direct 1 0 (mode hR m n) (mode hR m n) =
      2*(m*π)^2/3 + 2 - 2*(m:ℝ)^2/n^2 := by
  have hs := (weighted_pair hR (f := fun p => dx (mode hR m n) p * dx (mode hR m n) p)
    (fun x => Sine.slope m x * Sine.slope m x)
    (fun y => Sine.wave n y * Sine.wave n y) (by
      filter_upwards [mode_dx hR m n] with p hp
      rw [hp]
      unfold Sine.slope Sine.wave freq
      ring)).2
  change _ = 16 * (xxcc m * _ + _ * xxss n) at hs
  simp only [direct, one_mul, zero_mul, add_zero]
  rw [hs, xxcc_eval m hm, xxss_eval hn, slope_square hm, orthogonal_Icc hn hn,
    if_pos rfl]
  unfold freq
  field_simp
  ring

lemma weighted_cross (hR : Regular 4 R) (m n : ℕ) :
    IntegrableOn (fun p => weight p * (dx (mode hR m n) p * dy (mode hR n m) p)) R.pts ∧
    (∫ p in R.pts, weight p * (dx (mode hR m n) p * dy (mode hR n m) p)) =
      32 * xxsc m n * sc m n := by
  have hs := weighted_pair hR
    (f := fun p => dx (mode hR m n) p * dy (mode hR n m) p)
    (fun x => Sine.slope m x * Sine.wave n x)
    (fun y => Sine.slope m y * Sine.wave n y) (by
      filter_upwards [mode_dx hR m n, mode_dy hR n m] with p hp hq
      rw [hp, hq]
      unfold Sine.slope Sine.wave freq
      ring)
  refine ⟨hs.1, hs.2.trans ?_⟩
  unfold xxsc sc
  ring

lemma mixed_moments (hR : Regular 4 R) (m n : ℕ) :
    mixed (mode hR m n) (mode hR n m) =
      32 * xxsc m n * sc m n + 32 * xxsc n m * sc n m := by
  have h₁ := weighted_cross hR m n
  have h₂ := weighted_cross hR n m
  unfold mixed
  simp_rw [mul_add (weight _), mul_comm (dy (mode hR m n) _)]
  rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]

end Polygon.Square.Domain
