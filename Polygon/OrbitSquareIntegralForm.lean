import Polygon.OrbitSquareIntegralVerified

/-! The direct energy polynomial and first variation of the shear on
the entire Dirichlet space. The direct mixed term is exactly the
coefficient of uv, with no factor of two left implicit. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical
variable {R : Body} {m n : ℕ}

lemma dx_L2 (F : H R) : MemLp (dx F) 2 volume :=
  (Tangential.face (Real.pi/4)).toContinuousLinearMap.comp_memLp F.val.val

lemma dy_L2 (F : H R) : MemLp (dy F) 2 volume :=
  (CornerRate.tangent (Real.pi/4)).toContinuousLinearMap.comp_memLp F.val.val

lemma integrable_cross (F G : H R) :
    IntegrableOn (fun p => dx F p * dy G p + dy F p * dx G p) R.pts :=
  (((dx_L2 F).integrable_mul (dy_L2 G)).add ((dy_L2 F).integrable_mul (dx_L2 G))).integrableOn

lemma weight_continuous : Continuous weight := by
  have hx : Continuous X :=
    (Tangential.face (Real.pi/4)).continuous_of_finiteDimensional.add continuous_const
  have hy : Continuous Y :=
    (CornerRate.tangent (Real.pi/4)).continuous_of_finiteDimensional.add continuous_const
  unfold weight
  fun_prop

theorem direct_expansion (u v : ℝ) (F G : H R) :
    direct u v F G =
      u^2 * direct 1 0 F G + (u*v) * mixed F G + v^2 * direct 0 1 F G := by
  have hi (f : Plane → ℝ) (hf : IntegrableOn f R.pts) (a : ℝ) :
      Integrable (fun p => a * (weight p * f p)) (volume.restrict R.pts) :=
    Integrable.const_mul
      (IntegrableOn.continuousOn_mul weight_continuous.continuousOn hf R.compact) a
  have h₁ := hi (fun p => dx F p * dx G p)
    ((dx_L2 F).integrable_mul (dx_L2 G)).integrableOn (u^2)
  have h₂ := hi _ (integrable_cross F G) (u*v)
  have h₃ := hi (fun p => dy F p * dy G p)
    ((dy_L2 F).integrable_mul (dy_L2 G)).integrableOn (v^2)
  simp only [direct, mixed, one_mul, zero_mul, add_zero, zero_add]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h₁ h₂, ← integral_add (h₁.fun_add h₂) h₃]
  apply integral_congr_ae
  filter_upwards with p
  ring

def shearEnergy (F G : H R) (t : ℝ) :=
  ∫ p in R.pts, dx F p * dx G p + (dy F p - t*dx F p) * (dy G p - t*dx G p)

lemma shear_expansion (F G : H R) (t : ℝ) :
    shearEnergy F G t =
      (∫ p in R.pts, dx F p * dx G p + dy F p * dy G p) +
        t * shearTerm F G + t^2 * (∫ p in R.pts, dx F p * dx G p) := by
  have h₁ : IntegrableOn (fun p => dx F p * dx G p) R.pts :=
    ((dx_L2 F).integrable_mul (dx_L2 G)).integrableOn
  have h₂ : IntegrableOn (fun p => dy F p * dy G p) R.pts :=
    ((dy_L2 F).integrable_mul (dy_L2 G)).integrableOn
  have h₃ := Integrable.const_mul (integrable_cross F G) (-t)
  have h₄ := Integrable.const_mul h₁ (t^2)
  have neg (a : ℝ) : t * (-a) = (-t)*a := by ring
  rw [shearEnergy, shearTerm, neg, ← integral_const_mul (-t),
    ← integral_const_mul, ← integral_add (Integrable.fun_add h₁ h₂) h₃,
    ← integral_add ((Integrable.fun_add h₁ h₂).fun_add h₃) h₄]
  apply integral_congr_ae
  filter_upwards with p
  ring

theorem shear_deriv (F G : H R) :
    HasDerivAt (shearEnergy F G) (shearTerm F G) 0 := by
  rw [funext (shear_expansion F G)]
  let a := ∫ p in R.pts, dx F p * dx G p + dy F p * dy G p
  let b := ∫ p in R.pts, dx F p * dx G p
  have ht := hasDerivAt_id' (0:ℝ)
  simpa only [a, b, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero,
    one_mul, zero_add] using!
    (((hasDerivAt_const (0:ℝ) a).fun_add (ht.mul_const (shearTerm F G))).fun_add
      ((ht.pow 2).mul_const b))

theorem shear_doublet (hR : Regular 4 R) (ho : Odd (m+n)) :
    HasDerivAt (shearEnergy (mode hR m n) (mode hR n m)) (off m n) 0 := by
  rw [← D₀ hR ho]
  exact shear_deriv _ _

end Polygon.Square.Domain
