import Polygon.SharpTruncateBump

/-! # The two mass terms of a localized trial
The local amplitude bound is needed only almost everywhere. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set
variable {f : Plane → ℝ} {c : Plane} {h C b : ℝ}

lemma local_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Lp E 2 (volume : Measure Plane)) (hh : 0 < h)
    (hv : ∀ᵐ x ∂volume, (x ∈ closedBall c (2*h) → ‖v x‖ ≤ b) ∧
      (x ∉ closedBall c (2*h) → v x = 0)) :
    ‖v‖^2 ≤ 4*π*h^2 * b^2 := by
  let B := closedBall c (2*h)
  have hm : MeasurableSet B := measurableSet_closedBall
  have hi : Integrable (B.indicator (fun _ : Plane => b^2)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner v v) hi ?_).trans_eq ?_
  · filter_upwards [hv] with x hx
    by_cases hx' : x ∈ B
    · rw [indicator_of_mem hx',real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx.1 hx') 2
    rw [indicator_of_notMem hx',hx.2 hx',inner_zero_left]
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,ball_area c hh]

theorem Test.local_bound (hf : Test c h C f) (M : Multiplier f)
    (hh : 0 < h) (u : Strict.Scalar)
    (hu : ∀ᵐ x ∂volume, x ∈ closedBall c (2*h) → ‖u x‖ ≤ b) :
    ‖M.scalar u‖^2 ≤ 4*π*h^2 * b^2 ∧
      ‖M.deriv u‖^2 ≤ 4*π*h^2 * (b * (C / h))^2 := by
  constructor
  · apply local_norm (c:=c) _ hh
    filter_upwards [hu,M.scalar_eq u] with x hx he
    rw [he]
    constructor
    · intro hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf.size x)).trans (hx hi)
    intro ho
    rw [image_eq_zero_of_notMem_tsupport (fun h' => ho (hf.support h')),zero_mul]
  apply local_norm (c:=c) _ hh
  filter_upwards [hu,M.deriv_eq u] with x hx he
  rw [he]
  constructor
  · intro hi
    rw [norm_smul]
    exact mul_le_mul (hx hi) (hf.grad x) (norm_nonneg _) ((norm_nonneg _).trans (hx hi))
  intro ho
  rw [Strict.grad,fderiv_of_notMem_tsupport ℝ (fun h' => ho (hf.support h')),map_zero,smul_zero]

end Polygon.Sharp.Truncate

