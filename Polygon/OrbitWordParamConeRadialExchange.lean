import Polygon.OrbitWordParamConeRadialBeam

/-! # Transfer of a uniform scalar interval estimate through a localized chord integral -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Transfer.NormalForm.Cone

variable {μ : Measure (ℝ × ℝ)} [SFinite μ] {ε : ℝ}

def tested (μ : Measure (ℝ × ℝ)) (ε : ℝ) (W : Slab) (r s h p T : ℝ) :=
  ∫ v in near ε, response W r s h p T v ∂μ

lemma tested_meas (μ : Measure (ℝ × ℝ)) [SFinite μ] (ε : ℝ) (W : Slab)
    {x y : ℝ → ℝ} (hx : Measurable x) (hy : Measurable y) (h p T : ℝ) :
    Measurable (fun t => tested μ ε W (x t) (y t) h p T) := by
  have hm : Measurable (fun z : ℝ × ℝ × ℝ => response W (x z.1) (y z.1) h p T z.2) :=
    (Complex.continuous_ofReal.measurable.comp measurable_snd.snd).mul
      (W.planar_meas (D:=fun z : ℝ × ℝ × ℝ => chord (x z.1) (y z.1) z.2.1)
        (q:=fun _ => p) (by unfold chord;fun_prop) measurable_const h T)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=μ.restrict (near ε))).measurable

lemma tested_cost (W : Slab) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {μ : Measure (ℝ × ℝ)}, Integrable (fun v => |v.2|) μ →
      (∫ v, |v.2| ∂μ) ≤ 38 → ∀ ε r s h p T : ℝ,
      ‖tested μ ε W r s h p T‖ ≤ M*(1+|p/h|) := by
  obtain ⟨c,hc,he⟩ := W.planar_cost
  refine ⟨38*c,by positivity,fun {μ} hi hu ε r s h p T => ?_⟩
  refine (norm_integral_le_of_norm_le
    (hi.integrableOn.mul_const (c*(1+|p/h|))) ?_).trans ?_
  · filter_upwards with v
    rw [response,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he _ (chord_nonneg ..) _ _ _) (abs_nonneg _)
  rw [integral_mul_const,mul_assoc]
  exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral hi
    (ae_of_all _ fun _ => abs_nonneg _)).trans hu) (by positivity)

lemma tested_pass (hi : Integrable (fun v => |v.2|) μ)
    (hu : (∫ v, |v.2| ∂μ) ≤ 38)
    (W : Slab) {f : ℝ → ℂ} (hf : Measurable f) (hi' : IntegrableOn f (Ioc (0:ℝ) 1))
    {x y : ℝ → ℝ} (hx : Measurable x) (hy : Measurable y) (h p T : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ q : ℝ, |q-1| < ε →
      ‖∫ t in (0:ℝ)..1, f t * W.planar (chord (x t) (y t) q) h p T‖ ≤ B) :
    ‖∫ t in (0:ℝ)..1, f t * tested μ ε W (x t) (y t) h p T‖ ≤ 38*B := by
  let F (v : ℝ × ℝ) (t : ℝ) := f t * W.planar (chord (x t) (y t) v.1) h p T
  have hm : Measurable (Function.uncurry F) := (hf.comp measurable_snd).mul
    (W.planar_meas (D:=fun z : (ℝ × ℝ) × ℝ => chord (x z.2) (y z.2) z.1.1)
      (q:=fun _ => p) (by unfold chord;fun_prop) measurable_const h T)
  obtain ⟨c,hc,he⟩ := W.planar_cost
  let H := fun t => ‖f t‖ * (c*(1+|p/h|))
  have hH : IntegrableOn H (Ioc (0:ℝ) 1) := hi'.norm.mul_const _
  have he' (v t) : ‖F v t‖ ≤ H t := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (he _ (chord_nonneg ..) _ _ _) (norm_nonneg _)
  have hiF (v) : IntegrableOn (F v) (Ioc (0:ℝ) 1) :=
    hH.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (he' v))

  have hs : Measurable (fun v : ℝ × ℝ => (v.2:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_snd
  have hc' : Integrable (fun v : ℝ × ℝ => (v.2:ℂ)) μ := by
    refine hi.mono' hs.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Complex.norm_real,Real.norm_eq_abs]
  have hh := exchange (μ:=μ.restrict (near ε)) (ν:=volume.restrict (Ioc (0:ℝ) 1))
    hs hc'.integrableOn hm (Eventually.of_forall hiF)
    (fun v => integral_mono (hiF v).norm hH (he' v))
  have h₁ (t : ℝ) : f t * tested μ ε W (x t) (y t) h p T =
      ∫ v in near ε, (v.2:ℂ) * F v t ∂μ := by
    rw [tested,←integral_const_mul]
    simp only [response,F,mul_left_comm (f t)]
  simp_rw [intervalIntegral.integral_of_le zero_le_one,h₁]
  rw [hh.2.2]
  refine (norm_integral_le_of_norm_le (hi.integrableOn.mul_const B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (near_meas ε)] with v hv
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [←intervalIntegral.integral_of_le zero_le_one]
    exact hb _ hv
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral hi
    (ae_of_all _ fun _ => abs_nonneg _)).trans hu) hB

end Polygon.CornerRate.Sector.Radial
