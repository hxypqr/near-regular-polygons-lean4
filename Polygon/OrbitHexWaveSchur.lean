import Polygon.OrbitHexWaveBrackets

/-! Schur's estimate in two different local coordinate charts. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Tail Filter
open scoped InnerProductSpace ComplexConjugate

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma schur_point {K f : X → ℂ} {M : ℝ} (hm : 0 < M)
    (hk : Integrable (fun y => ‖K y‖) μ) (hb : (∫ y, ‖K y‖ ∂μ) ≤ M)
    (hf : Integrable (fun y => ‖K y‖ * ‖f y‖^2) μ) :
    ‖∫ y, K y * f y ∂μ‖^2 ≤ M * ∫ y, ‖K y‖ * ‖f y‖^2 ∂μ := by
  by_cases hi : Integrable (fun y => K y * f y) μ
  · let r := ‖∫ y, K y * f y ∂μ‖
    have hr : 0 ≤ r := norm_nonneg _
    have h₁ : (2*M*r)*r ≤ ∫ y, 2*M*r*‖K y * f y‖ ∂μ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (by positivity)
    have h₂ : (∫ y, 2*M*r*‖K y * f y‖ ∂μ) ≤
        ∫ y, r^2 * ‖K y‖ + M^2 * (‖K y‖ * ‖f y‖^2) ∂μ := by
      apply integral_mono (hi.norm.const_mul _) ((hk.const_mul _).add (hf.const_mul _))
      intro y
      simp only [Pi.add_apply,norm_mul]
      nlinarith [mul_nonneg (norm_nonneg (K y)) (sq_nonneg (r - M*‖f y‖))]
    rw [integral_add (hk.const_mul _) (hf.const_mul _)] at h₂
    simp only [integral_const_mul] at h₁ h₂
    change r^2 ≤ _
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg r)]
  · rw [integral_undef hi,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg hm.le (integral_nonneg (fun _ => by positivity))

abbrev LpSpace (μ : Measure X) := Lp ℂ 2 μ

lemma square_integral (f : LpSpace μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  have he := real_inner_self_eq_norm_sq f
  rw [L2.inner_def] at he
  simpa only [real_inner_self_eq_norm_sq] using he

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {I J : F →ₗᵢ[ℂ] LpSpace μ} {D : Operators F} {K : X → X → ℂ}

def Realized (I J : F →ₗᵢ[ℂ] LpSpace μ) (D : Operators F) (K : X → X → ℂ) : Prop :=
  ∀ v, ∀ᵐ x ∂μ, J (D v) x = ∫ y, K x y * I v y ∂μ

structure Rows (μ : Measure X) (K : X → X → ℂ) (M : ℝ) : Prop where
  measurable : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ)
  row : ∀ x, Integrable (fun y => ‖K x y‖) μ
  col : ∀ y, Integrable (fun x => ‖K x y‖) μ
  left : ∀ x, (∫ y, ‖K x y‖ ∂μ) ≤ M
  right : ∀ y, (∫ x, ‖K x y‖ ∂μ) ≤ M

variable [SFinite μ] {M : ℝ}

lemma Rows.weighted (H : Rows μ K M) (f : LpSpace μ) :
    let W := fun p : X × X => ‖K p.1 p.2‖ * ‖f p.2‖^2
    Integrable W (μ.prod μ) ∧
      (∫ x, ∫ y, W (x,y) ∂μ ∂μ) ≤ M * ‖f‖^2 := by
  let W := fun p : X × X => ‖K p.1 p.2‖ * ‖f p.2‖^2
  have hi : Integrable (fun y => ‖f y‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hm : AEStronglyMeasurable W (μ.prod μ) :=
    H.measurable.norm.mul hi.aestronglyMeasurable.comp_snd
  have hc (y : X) : (∫ x, ‖W (x,y)‖ ∂μ) ≤ M * ‖f y‖^2 := by
    simp only [W,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)),
      integral_mul_const]
    exact mul_le_mul_of_nonneg_right (H.right _) (by positivity)
  have hg : Integrable W (μ.prod μ) := by
    refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ (fun y =>
      (H.col y).mul_const (‖f y‖^2)),?_⟩
    refine (hi.const_mul M).mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hc y
  refine ⟨hg,?_⟩
  change (∫ x, ∫ y, W (x,y) ∂μ ∂μ) ≤ _
  rw [integral_integral_swap (f:=fun x y => W (x,y)) hg,← square_integral,← integral_const_mul]
  refine integral_mono_ae hg.integral_prod_right (hi.const_mul M) ?_
  filter_upwards with y
  simp only [W,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (H.right _) (by positivity)

theorem Realized.norm (hd : Realized I J D K) (H : Rows μ K M) (hm : 0 < M) :
    ‖D‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hm.le
  intro v
  obtain ⟨hg,hg'⟩ := H.weighted (I v)
  apply le_of_sq_le_sq _ (mul_nonneg hm.le (norm_nonneg _))
  rw [← J.norm_map,← square_integral,mul_pow,← I.norm_map]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (J (D v)))).mp
    (Lp.memLp (J (D v)))
  refine (integral_mono_ae hi (hg.integral_prod_left.const_mul M) ?_).trans ?_
  · filter_upwards [hd v,hg.prod_right_ae] with x hx hfx
    rw [hx]
    exact schur_point hm (H.row x) (H.left x) hfx
  · rw [integral_const_mul,pow_two M,mul_assoc]
    exact mul_le_mul_of_nonneg_left hg' hm.le

end Polygon.Hexagon.Packet.Strict
