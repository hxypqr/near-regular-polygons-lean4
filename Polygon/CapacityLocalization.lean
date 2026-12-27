import Polygon.CapacityCompact

/-! Localization of the missing energy. The assumptions concern smooth
multiplication, the quotient of outer eigenfunctions, and weak convergence
of ground-state energy measures. There is no input about cluster shifts. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Real
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : ℕ → ℕ → ℝ}
    {P : ∀ i, Pair H V (x i) (y i)}

lemma projection_estimate {u w t : V} {A B : ℝ} (ha : 0 ≤ A)
    (ht : ⟪u,t⟫ = 0) (hw : |⟪w,t⟫| ≤ A * ‖t‖) (hb : ‖u-w-t‖ ≤ B) :
    |‖u‖-‖w‖| ≤ A + 2*B := by
  have hB := (norm_nonneg _).trans hb
  have h₁ : ‖t‖ ≤ A+B := by
    have he := (abs_real_inner_le_norm (u-w-t) t).trans (mul_le_mul_of_nonneg_right hb
      (norm_nonneg t))
    rw [inner_sub_left,inner_sub_left,ht,real_inner_self_eq_norm_sq] at he
    by_cases h : ‖t‖ = 0
    · rw [h]; exact add_nonneg ha hB
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
    nlinarith [(abs_le.mp he).1,(abs_le.mp hw).1]
  refine (abs_norm_sub_norm_le u w).trans ?_
  have h := norm_add_le (u-w-t) t
  rw [sub_add_cancel] at h
  linarith

/-- Multiplication by the moving eigenfunction quotient identifies the two
missing parts modulo an inner-domain function. -/
lemma Pair.quotient_modulo {x y : ℕ → ℝ} (P : Pair H V x y) (j : ℕ)
    (G : V →ₗ[ℝ] V) (hp : ∀ t ∈ P.K, G t ∈ P.K)
    (hq : G (x 0 • P.q (P.u 0)) = x j • P.q (P.u j)) :
    P.missing j - G (P.missing 0) ∈ P.K := by
  rw [Pair.missing,Pair.missing,smul_sub,smul_sub,map_sub,hq,sub_sub_sub_cancel_left]
  exact P.K.sub_mem (hp _ (P.K.smul_mem _ (P.k_mem _))) (P.K.smul_mem _ (P.k_mem _))

variable {Y Ω T : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure Y} {g : ℕ → Y → ℝ}

lemma root_integral_close [IsProbabilityMeasure μ] {f g : Y → ℝ} {ε : ℝ} (he : 0 < ε)
    (hf : Integrable (fun x => (f x)^2) μ) (hg : Integrable (fun x => (g x)^2) μ)
    (h : ∀ x, |(f x)^2 - (g x)^2| ≤ ε^2) :
    |√(∫ x, (f x)^2 ∂μ) - √(∫ x, (g x)^2 ∂μ)| ≤ ε := by
  have hi : |(∫ x, (f x)^2 ∂μ) - (∫ x, (g x)^2 ∂μ)| ≤ ε^2 := by
    rw [← integral_sub hf hg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (ε^2))
      (Eventually.of_forall fun x => ?_)).trans_eq (by simp)
    exact (Real.norm_eq_abs _).trans_le (h x)
  have ha := sq_sqrt (show 0 ≤ ∫ x, (f x)^2 ∂μ from integral_nonneg fun _ => sq_nonneg _)
  have hb := sq_sqrt (show 0 ≤ ∫ x, (g x)^2 ∂μ from integral_nonneg fun _ => sq_nonneg _)
  have h₁ := sqrt_nonneg (∫ x, (f x)^2 ∂μ)
  have h₂ := sqrt_nonneg (∫ x, (g x)^2 ∂μ)
  rw [abs_le]
  constructor
  · by_contra! hc
    nlinarith [(abs_le.mp hi).1, mul_nonneg he.le h₁]
  · by_contra! hc
    nlinarith [(abs_le.mp hi).2, mul_nonneg he.le h₂]

/-- T indexes smooth scalar test functions on the containing disk Ω.
The two multiplication estimates are respectively the product rule and
integration by parts against an inner-domain function. -/
structure Localization (C : CompactInput P) (g : ℕ → Y → ℝ) (μ : Measure Y)
    (Ω T : Type*) [MeasurableSpace Ω] where
  measures : ℕ → Measure Ω
  probability : ∀ i, IsProbabilityMeasure (measures i)
  test : T → Ω → ℝ
  restrict : T → Y → ℝ
  integrable : ∀ t, Integrable (fun z => (restrict t z)^2) μ
  weak : ∀ t, Tendsto (fun i => ∫ z, (test t z)^2 ∂(measures i)) atTop
    (𝓝 (∫ z, (restrict t z)^2 ∂μ))
  mult : T → V →ₗ[ℝ] V
  product_rule : ∀ t, ∃ A : ℝ, ∀ᶠ i in atTop,
    let w := (P i).missing 0
    |‖mult t w‖ - ‖w‖ * √(∫ z, (test t z)^2 ∂(measures i))| ≤ A*‖C.inclusion w‖
  parts : ∀ t, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ v ∈ (P i).K,
    |⟪mult t ((P i).missing 0),v⟫| ≤ A*‖C.inclusion ((P i).missing 0)‖ * ‖v‖
  quotient : ℕ → ℕ → V →ₗ[ℝ] V
  preserves : ∀ i j, ∀ v ∈ (P i).K, quotient i j v ∈ (P i).K
  identifies : ∀ i j, quotient i j (x i 0 • (P i).q ((P i).u 0)) =
    x i j • (P i).q ((P i).u j)
  approximation : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ t : T, ∃ A : ℝ,
    (∀ z, |(restrict t z)^2 - (g j z)^2| ≤ ε^2) ∧
    ∀ᶠ i in atTop, ∀ v ∈ (P i).Q,
      ‖quotient i j v - mult t v‖ ≤ ε*‖v‖ + A*‖C.inclusion v‖

end Polygon.Capacity

