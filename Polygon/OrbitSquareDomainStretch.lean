import Polygon.OrbitSquareDomainGradient
import Polygon.OrbitSquareIntegralBase
import Polygon.OrbitSquareSineMode
import Polygon.SquareVerified

/-! First variation under the area-stationary stretch with factors 1+t and 1−t. -/

noncomputable section
namespace Polygon.Square.Domain
open Real MeasureTheory Set Tail.Physical
open scoped RealInnerProductSpace

variable {R : Body} {m n : ℕ}

private lemma square_separated (hR : Regular 4 R) (a : ℝ) (f g : ℝ → ℝ) (u : Plane → ℝ)
    (hu : u =ᵐ[volume.restrict R.pts] fun p => 2 * a * f (X p) * g (Y p))
    (hf : (∫ x in Icc (0:ℝ) 1, f x ^ 2) = 1/2)
    (hg : (∫ y in Icc (0:ℝ) 1, g y ^ 2) = 1/2) :
    (∫ p in R.pts, u p ^ 2) = a^2 := by
  let w (z : ℝ × ℝ) := f z.1 ^ 2 * g z.2 ^ 2
  calc
    _ = (2 * a)^2 * ∫ p in R.pts, w (coords p) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hu] with p hp
      rw [hp, coords_apply]
      dsimp [w]
      ring
    _ = _ := by
      rw [(coords_restricted hR).integral_comp' w]
      change (2 * a)^2 * (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
        f z.1 ^ 2 * g z.2 ^ 2 ∂volume.prod volume) = _
      rw [setIntegral_prod_mul (fun x => f x ^ 2) (fun y => g y ^ 2), hf, hg]
      ring

lemma dx_square (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    (∫ p in R.pts, dx (mode hR m n) p ^ 2) = (m * π)^2 :=
  square_separated hR _ (fun x => cos (m*π*x)) (fun y => sin (n*π*y)) _
    (mode_dx hR m n) (Sine.cos_square hm) (Sine.sin_square hn)

lemma dy_square (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    (∫ p in R.pts, dy (mode hR m n) p ^ 2) = (n * π)^2 :=
  square_separated hR _ (fun x => sin (m*π*x)) (fun y => cos (n*π*y)) _
    (mode_dy hR m n) (Sine.sin_square hm) (Sine.cos_square hn)

/-- Dirichlet energy pulled back under the diagonal stretch. -/
def stretchEnergy (v : H R) (t : ℝ) : ℝ :=
  (1-t)/(1+t) * (∫ p in R.pts, dx v p ^ 2) + (1+t)/(1-t) * (∫ p in R.pts, dy v p ^ 2)

/-- The corresponding mass uses the constant Jacobian. -/
def stretchMass (v : H R) (t : ℝ) : ℝ := (1+t)*(1-t) * ⟪embed R v,embed R v⟫

lemma stretch_coordinate (t : ℝ) : ((1+t)^2 - (1-t)^2)/4 = t := by ring

lemma stretchMass_deriv (v : H R) : HasDerivAt (stretchMass v) 0 0 := by
  have ht := hasDerivAt_id' (0:ℝ)
  convert (((ht.const_add 1).mul (ht.const_sub 1)).mul_const ⟪embed R v,embed R v⟫) using 1 <;> try rfl
  norm_num

theorem stretchEnergy_deriv (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    HasDerivAt (stretchEnergy (mode hR m n)) (stretch m n) 0 := by
  have ht := hasDerivAt_id' (0:ℝ)
  have h₁ := (ht.const_sub 1).div (ht.const_add 1) (by norm_num)
  have h₂ := (ht.const_add 1).div (ht.const_sub 1) (by norm_num)
  convert (h₁.mul_const (∫ p in R.pts, dx (mode hR m n) p ^ 2)).add
    (h₂.mul_const (∫ p in R.pts, dy (mode hR m n) p ^ 2)) using 1 <;> try rfl
  rw [dx_square hR hm hn,dy_square hR hm hn,stretch]
  ring

/-- The first derivative of half the diagonal difference is B₀. -/
theorem stretch_doublet (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    HasDerivAt (fun t => (stretchEnergy (mode hR m n) t -
      stretchEnergy (mode hR n m) t)/2) (stretch m n) 0 := by
  convert ((stretchEnergy_deriv hR hm hn).sub (stretchEnergy_deriv hR hn hm)).div_const 2 using 1 <;> try rfl
  unfold stretch
  ring

/-- First-order mass-normalized diagonal of the stretched energy form. -/
theorem stretch_quotient (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    HasDerivAt (fun t => stretchEnergy (mode hR m n) t / stretchMass (mode hR m n) t)
      (stretch m n) 0 := by
  have h₀ : stretchMass (mode hR m n) 0 = 1 := by
    rw [stretchMass, mode_orthogonal hR hm hn hm hn]
    simp
  have h := (stretchEnergy_deriv hR hm hn).div (stretchMass_deriv _) (by rw [h₀]; norm_num)
  simp only [h₀, mul_one, mul_zero, sub_zero, one_pow, div_one] at h
  exact h

theorem stretch_integral (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) :
    (∫ p in R.pts, 2 * (dy (mode hR m n) p ^ 2 - dx (mode hR m n) p ^ 2)) =
      stretch m n := by
  have hx : IntegrableOn (fun p => dx (mode hR m n) p ^ 2) R.pts := by
    by_contra h
    have he := dx_square hR hm hn
    rw [integral_undef h] at he
    exact (ne_of_gt (by positivity : 0 < (m * π)^2)) he.symm
  have hy : IntegrableOn (fun p => dy (mode hR m n) p ^ 2) R.pts := by
    by_contra h
    have he := dy_square hR hm hn
    rw [integral_undef h] at he
    exact (ne_of_gt (by positivity : 0 < (n * π)^2)) he.symm
  rw [integral_const_mul, integral_sub hy hx, dx_square hR hm hn, dy_square hR hm hn, stretch]
  ring

end Polygon.Square.Domain
