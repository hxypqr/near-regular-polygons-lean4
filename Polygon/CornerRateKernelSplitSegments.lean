import Polygon.CornerRateKernelSplitPoint

/-! Time changes and covariance identities for the two pieces of a scalar
Brownian motion split at an arbitrary interior time. -/

noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

structure Cut where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  total : a + b = 1

namespace Cut
variable (c : Cut)

def point : T := ⟨c.a, c.ha.le, by linarith [c.hb, c.total]⟩

def before (u : T) : T :=
  ⟨c.a * u.val, mul_nonneg c.ha.le u.property.1, by
    nlinarith [u.property.2, c.ha, c.hb, c.total]⟩

def after (u : T) : T :=
  ⟨c.a + c.b * u.val, add_nonneg c.ha.le (mul_nonneg c.hb.le u.property.1), by
    nlinarith [u.property.2, c.hb, c.total]⟩

lemma le_point (u : T) : c.before u ≤ c.point :=
  mul_le_of_le_one_right c.ha.le u.property.2

lemma point_le (u : T) : c.point ≤ c.after u :=
  le_add_of_nonneg_right (mul_nonneg c.hb.le u.property.1)

@[simp] lemma before_end : c.before endpoint = c.point := by
  apply Subtype.ext
  exact mul_one _

@[simp] lemma after_end : c.after endpoint = endpoint := by
  apply Subtype.ext
  change c.a + c.b * 1 = 1
  rw [mul_one, c.total]

lemma cover (u : T) : (∃ v, c.before v = u) ∨ (∃ v, c.after v = u) := by
  rcases le_total u.val c.a with h | h
  · left
    refine ⟨⟨u.val/c.a, div_nonneg u.property.1 c.ha.le,
      (div_le_one c.ha).mpr h⟩, Subtype.ext ?_⟩
    exact mul_div_cancel₀ _ c.ha.ne'
  right
  refine ⟨⟨(u.val-c.a)/c.b, div_nonneg (sub_nonneg.mpr h) c.hb.le,
    (div_le_one c.hb).mpr (by linarith [c.total,u.property.2])⟩, Subtype.ext ?_⟩
  change c.a + c.b * ((u.val-c.a)/c.b) = u.val
  rw [mul_div_cancel₀ _ c.hb.ne', add_sub_cancel]

def first : RPath →L[ℝ] RPath :=
  (√c.a)⁻¹ • ContinuousMap.compCLM ℝ ℝ ⟨c.before, by unfold before; fun_prop⟩

def second : RPath →L[ℝ] RPath :=
  (√c.b)⁻¹ • (ContinuousMap.compCLM ℝ ℝ ⟨c.after, by unfold after; fun_prop⟩ -
    ContinuousMap.compCLM ℝ ℝ ⟨fun _ => c.point, continuous_const⟩)

lemma first_apply (γ : RPath) (u : T) : c.first γ u = (√c.a)⁻¹ * γ (c.before u) := rfl

lemma second_apply (γ : RPath) (u : T) :
    c.second γ u = (√c.b)⁻¹ * (γ (c.after u) - γ c.point) := rfl

lemma min_before (u v : T) :
    (min (c.before u) (c.before v)).val = c.a * (min u v).val := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (show c.before u ≤ c.before v from
      mul_le_mul_of_nonneg_left (show u.val ≤ v.val from h) c.ha.le)]
    rfl
  rw [min_eq_right h, min_eq_right (show c.before v ≤ c.before u from
    mul_le_mul_of_nonneg_left (show v.val ≤ u.val from h) c.ha.le)]
  rfl

lemma min_after (u v : T) :
    (min (c.after u) (c.after v)).val = c.a + c.b * (min u v).val := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (show c.after u ≤ c.after v from
      add_le_add_right (mul_le_mul_of_nonneg_left (show u.val ≤ v.val from h) c.hb.le) c.a)]
    rfl
  rw [min_eq_right h, min_eq_right (show c.after v ≤ c.after u from
    add_le_add_right (mul_le_mul_of_nonneg_left (show v.val ≤ u.val from h) c.hb.le) c.a)]
  rfl

lemma eval_memLp (t : T) : MemLp (fun γ : RPath => γ t) 2 standardReal := by
  haveI := standardReal_spec.gaussian
  exact ((IsGaussian.hasGaussianLaw_id (μ := standardReal)).map
    (ContinuousMap.evalCLM ℝ t)).memLp_two

lemma first_cov (u v : T) :
    (∫ γ, c.first γ u * c.first γ v ∂standardReal) = (min u v).val := by
  simp_rw [first_apply, show ∀ s x y : ℝ, s*x*(s*y) = s^2*(x*y) by intro; intros; ring]
  rw [integral_const_mul, standardReal_spec.product, min_before, inv_pow, sq_sqrt c.ha.le,
    inv_mul_cancel_left₀ c.ha.ne']

lemma second_cov (u v : T) :
    (∫ γ, c.second γ u * c.second γ v ∂standardReal) = (min u v).val := by
  have hi (s t : T) : Integrable (fun γ : RPath => γ s * γ t) standardReal :=
    (eval_memLp s).integrable_mul (eval_memLp t)
  simp_rw [second_apply, show ∀ s x y : ℝ, s*x*(s*y) = s^2*(x*y) by intros; ring]
  rw [integral_const_mul]
  simp_rw [sub_mul, mul_sub]
  have hs (x : T) : Integrable
      (fun γ : RPath => γ x * γ (c.after v) - γ x * γ c.point) standardReal :=
    (hi x _).sub (hi x _)
  rw [integral_sub (hs _) (hs _),
    integral_sub (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _)]
  simp only [standardReal_spec.product, min_after, min_eq_right (c.point_le _),
    min_eq_left (c.point_le _), min_self, sub_self, sub_zero, inv_pow, sq_sqrt c.hb.le]
  change c.b⁻¹ * (c.a + c.b * (min u v).val - c.a) = _
  rw [add_sub_cancel_left, inv_mul_cancel_left₀ c.hb.ne']

lemma cross_cov (u v : T) :
    (∫ γ, c.first γ u * c.second γ v ∂standardReal) = 0 := by
  have hi (s t : T) : Integrable (fun γ : RPath => γ s * γ t) standardReal :=
    (eval_memLp s).integrable_mul (eval_memLp t)
  simp_rw [first_apply,second_apply, show ∀ a b x y : ℝ, a*x*(b*y) = a*b*(x*y) by
    intros; ring]
  rw [integral_const_mul]
  simp_rw [mul_sub]
  rw [integral_sub (hi _ _) (hi _ _),
    standardReal_spec.product, standardReal_spec.product,
    min_eq_left ((c.le_point u).trans (c.point_le v)),
    min_eq_left (c.le_point u), sub_self, mul_zero]

end Cut
end Polygon.CornerRate.Kernel.Split

