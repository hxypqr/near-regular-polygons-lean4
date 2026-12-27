import Polygon.OrbitWordParamConeWeak

/-! # Fubini for the weakly differentiated physical wave -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
open scoped ContDiff
variable {δ a b : ℝ} {T : Plane → Plane} {f g : Plane → ℂ}

namespace Test
variable (J : Test)

def weakKernel (δ : ℝ) (x y : Plane) :=
  ∫ t in J.span, J.field δ id x y t

def pair (δ : ℝ) (T : Plane → Plane) (f g : Plane → ℂ) :=
  ∫ x, g x * ∫ y, J.weakKernel δ (T x) (T y) * f y

lemma weak_formula (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    (hf : Measurable f) (hi : Integrable f)
    (hg : Measurable g) (hj : Integrable g) :
    (∫ t in J.span, J.weight t * pairing δ T f g t) = J.pair δ T f g := by
  let F := J.field δ T
  let G (x : Plane) (t : ℝ) := ∫ y, f y * F x y t
  obtain ⟨M,hM⟩ := J.field_data hd T
  have row (x) := exchange hf hi
    (show Measurable (Function.uncurry (F x)) from
      J.field_meas hd hT measurable_const measurable_fst measurable_snd)
    (ae_of_all _ (fun y => (hM x y).1)) (fun y => (hM x y).2)
  have hm : Measurable (Function.uncurry G) := by
    have h : Measurable (fun z : (Plane × ℝ) × Plane =>
        f z.2 * F z.1.1 z.2 z.1.2) :=
      (hf.comp measurable_snd).mul (J.field_meas hd hT (measurable_fst.comp measurable_fst)
        measurable_snd (measurable_snd.comp measurable_fst))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hpair := exchange hg hj hm (ae_of_all _ fun x => (row x).1)
    (fun x => (row x).2.1)

  refine Eq.trans ?_ (hpair.2.2.trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    unfold pairing G
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    unfold F field
    ring
  · unfold pair
    apply integral_congr_ae
    filter_upwards with x
    unfold G
    rw [(row x).2.2]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [mul_comm]
    rfl

lemma parts {p q : ℝ → ℂ} (hp : Continuous p)
    (hq : ∀ t, HasDerivAt q (p t) t) :
    (∫ t in J.span, J.φ t * p t) = ∫ t in J.span, J.weight t * q t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=J.lo) (b:=J.hi)
    (fun t _ => (J.smooth.differentiable (by simp) t).hasDerivAt)
    (fun t _ => hq t)
    ((J.smooth.continuous_deriv le_rfl).intervalIntegrable _ _)
    (hp.intervalIntegrable _ _)
  rw [J.left,J.right,zero_mul,zero_mul,sub_zero,zero_sub,
    intervalIntegral.integral_of_le J.ordered,intervalIntegral.integral_of_le J.ordered] at h
  simpa only [span,weight,neg_mul,integral_neg] using h

end Test

end Polygon.CornerRate.Sector
