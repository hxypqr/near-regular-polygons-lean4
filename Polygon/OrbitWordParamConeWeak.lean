import Polygon.OrbitWordParamConePairing

/-! # Distribution tests on a positive time interval

A bounded temporal weight on a compact subinterval of the positive
axis is dominated by one fixed Gaussian derivative. This bound remains
uniform in the two spatial inputs, including incidence lines.
-/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
open scoped ContDiff
variable {δ a b : ℝ} {T : Plane → Plane} {f g : Plane → ℂ}

open Angle.Sommerfeld

structure Test where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi
  φ : ℝ → ℂ
  smooth : ContDiff ℝ 1 φ
  left : φ lo = 0
  right : φ hi = 0

namespace Test

variable (J : Test)

def span := Ioc J.lo J.hi

def weight (t : ℝ) := -deriv J.φ t

lemma weight_cont : Continuous J.weight :=
  (J.smooth.continuous_deriv le_rfl).neg

lemma domination :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J.span, ‖J.weight t‖ ≤ C * testing 1 t := by
  have ht : Continuous (testing 1) := by unfold testing;fun_prop
  have hp (t) (h : t ∈ Icc J.lo J.hi) : 0 < testing 1 t := by
    have h' := J.pos.trans_le h.1
    unfold testing;positivity
  have hc : ContinuousOn (fun t => ‖J.weight t‖ / testing 1 t) (Icc J.lo J.hi) :=
    J.weight_cont.norm.continuousOn.div ht.continuousOn (fun t h => (hp t h).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 0 C,le_max_left _ _,fun t h => ?_⟩
  rw [← div_le_iff₀ (hp _ (Ioc_subset_Icc_self h))]
  exact (le_trans (le_abs_self _) (hC _ (Ioc_subset_Icc_self h))).trans (le_max_right _ _)

def field (δ : ℝ) (T : Plane → Plane) (x y : Plane) (t : ℝ) :=
  J.weight t * (retardedPair δ (T x) (T y) t : ℂ)

lemma field_meas (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    {Ω : Type} [MeasurableSpace Ω] {x y : Ω → Plane} {t : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) (ht : Measurable t) :
    Measurable (fun z => J.field δ T (x z) (y z) (t z)) :=
  (J.weight_cont.measurable.comp ht).mul (Complex.continuous_ofReal.measurable.comp
    (retarded_pair_meas hd (hT.comp hx) (hT.comp hy) ht))

lemma subset : J.span ⊆ Ioi (0:ℝ) := fun _ h => J.pos.trans h.1

lemma integrable (hd : δ ∈ Ioo 0 π) (x y : Plane) :
    IntegrableOn (fun t => testing 1 t * retardedPair δ x y t) (Ioi (0:ℝ)) := by
  by_cases h : x ∈ cone δ ∧ y ∈ cone δ
  · have hω := sub_pos.mpr hd.2
    have hr := (azimuth_data hd h.1).1
    have hs := (azimuth_data hd h.2).1
    simp only [retardedPair,if_pos h,mul_sub]
    exact (retarded_heat zero_lt_one hω hr hs _).1.sub
      (retarded_heat zero_lt_one hω hr hs _).1
  · simp only [retardedPair,if_neg h,mul_zero]
    exact integrableOn_zero

lemma field_data (hd : δ ∈ Ioo 0 π) (T : Plane → Plane) :
    ∃ M : ℝ, ∀ x y : Plane, IntegrableOn (J.field δ T x y) J.span ∧
      (∫ t in J.span, ‖J.field δ T x y t‖) ≤ M := by
  obtain ⟨C,hC,hw⟩ := J.domination
  refine ⟨C * (2*cost 1 (π-δ)), fun x y => ?_⟩
  let F := fun t => testing 1 t * retardedPair δ (T x) (T y) t
  have hf : IntegrableOn F (Ioi (0:ℝ)) := integrable hd (T x) (T y)
  have hi : IntegrableOn (fun x => C * |F x|) (Ioi (0:ℝ)) := hf.abs.const_mul C
  have hm : Measurable (J.field δ T x y) :=
    J.weight_cont.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (retarded_pair_meas hd (measurable_const (a := T x)) (measurable_const (a := T y))
        measurable_id))
  have he : ∀ᵐ t ∂volume.restrict J.span, ‖J.field δ T x y t‖ ≤ C * |F t| := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J.span from measurableSet_Ioc)] with t ht
    have hp : 0 < t := J.subset ht
    rw [field,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold F
    rw [abs_mul,abs_of_pos (show 0 < testing 1 t by unfold testing;positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw t ht) (abs_nonneg _)
  have h₀ := hi.mono_set J.subset
  have hj : IntegrableOn (J.field δ T x y) J.span := h₀.mono' hm.aestronglyMeasurable he
  refine ⟨hj,(integral_mono_ae hj.norm h₀ he).trans ?_⟩
  refine (setIntegral_mono_set hi (ae_of_all _ fun t => mul_nonneg hC (abs_nonneg _))
    (Eventually.of_forall fun _ hx => J.subset hx)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (retarded_bound hd zero_lt_one _ _) hC

end Test

end Polygon.CornerRate.Sector
