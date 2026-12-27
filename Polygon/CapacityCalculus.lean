import Polygon.CapacityCompact

/-! Energy and multiplication on the common containing disk. The
operator W represents square-integrable gradient fields. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Real
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Smooth products, the gradient representation of the energy,
and Green's identity for a test multiplier. -/
structure Calculus (ι : V →L[ℝ] H) (Ω W : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  smooth : Subalgebra ℝ C(Ω, ℝ)
  separates : smooth.SeparatesPoints
  grad : V →ₗᵢ[ℝ] W
  scalar : C(Ω, ℝ) →ₗ[ℝ] (W →L[ℝ] W)
  bounded : ∀ t, ‖scalar t‖ ≤ ‖t‖
  symmetric : ∀ t u v, ⟪scalar t u, v⟫ = ⟪u,scalar t v⟫
  mult : smooth → V →ₗ[ℝ] V
  deriv : smooth → H →L[ℝ] W
  lap : smooth → H →L[ℝ] H
  leibniz : ∀ t v, grad (mult t v) = scalar t.val (grad v) + deriv t (ι v)
  green : ∀ t u v, ⟪grad u,deriv t (ι v)⟫ =
    -⟪deriv t (ι u),grad v⟫ - ⟪ι u,lap t (ι v)⟫
  density : V → Measure Ω
  mass : ∀ v, density v Set.univ = ENNReal.ofReal (‖v‖^2)
  integrate : ∀ (t : smooth) v, (∫ a, (t.val a)^2 ∂(density v)) = ‖scalar t.val (grad v)‖^2

namespace Calculus
variable {Ω W : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : V →L[ℝ] H}
    (D : Calculus ι Ω W)

def law (v : V) (hv : 0 < ‖v‖^2) : ProbabilityMeasure Ω := by
  refine ⟨ENNReal.ofReal ((‖v‖^2)⁻¹) • D.density v,⟨?_⟩⟩
  rw [Measure.smul_apply,smul_eq_mul,D.mass,← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hv.ne',ENNReal.ofReal_one]

theorem product (v : V) (hv : 0 < ‖v‖^2) (t : D.smooth) :
    |‖D.mult t v‖ - ‖v‖ * √(∫ a, (t.val a)^2 ∂(D.law v hv : Measure Ω))| ≤
      ‖D.deriv t‖ * ‖ι v‖ := by
  have hv' : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (by intro hz; rw [← hz] at hv; norm_num at hv)
  change |‖D.mult t v‖ - ‖v‖ * √(∫ a, (t.val a)^2 ∂(ENNReal.ofReal ((‖v‖^2)⁻¹) •
    D.density v))| ≤ _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,D.integrate,
    ← div_eq_inv_mul,sqrt_div (sq_nonneg _),sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _),
    mul_div_cancel₀ _ hv'.ne',← D.grad.norm_map (D.mult t v),D.leibniz]
  exact (abs_norm_sub_norm_le _ _).trans
    (by rw [add_sub_cancel_left]; exact (D.deriv t).le_opNorm _)

theorem by_parts (t : D.smooth) (u v : V)
    (ho : ⟪u,D.mult t v⟫ = 0) :
    ⟪D.mult t u,v⟫ = 2*⟪D.deriv t (ι u),D.grad v⟫ + ⟪ι u,D.lap t (ι v)⟫ := by
  rw [← D.grad.inner_map_map u _,D.leibniz,inner_add_right,D.green] at ho
  rw [← D.grad.inner_map_map _ v,D.leibniz,inner_add_left,D.symmetric]
  linarith

theorem by_parts_bound (t : D.smooth) (u v : V) (ho : ⟪u,D.mult t v⟫ = 0) :
    |⟪D.mult t u,v⟫| ≤ (2*‖D.deriv t‖ + ‖D.lap t‖*‖ι‖)*‖ι u‖ * ‖v‖ := by
  rw [D.by_parts t u v ho]
  have h₁ := (abs_real_inner_le_norm (D.deriv t (ι u)) (D.grad v)).trans
    (mul_le_mul_of_nonneg_right ((D.deriv t).le_opNorm _) (norm_nonneg _))
  rw [D.grad.norm_map] at h₁
  have h₂ := (abs_real_inner_le_norm (ι u) (D.lap t (ι v))).trans
    (mul_le_mul_of_nonneg_left (((D.lap t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end Calculus
end Polygon.Capacity
