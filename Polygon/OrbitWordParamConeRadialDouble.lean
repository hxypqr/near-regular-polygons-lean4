import Polygon.OrbitWordParamConeRadialExchange

/-! # Passing one or two angular averages through the physical interval test -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Transfer.NormalForm.Cone

variable {μ ν : Measure (ℝ × ℝ)} [SFinite μ] [SFinite ν] {ε η : ℝ}
    {x y X Y : ℝ → ℝ} {f : ℝ → ℂ} {B : ℝ}

lemma with_pulse (V : Slab) {f : ℝ → ℂ} (hi : IntegrableOn f (Ioc (0:ℝ) 1))
    {d : ℝ → ℝ} (hd : Measurable d) (hn : ∀ t, 0 ≤ d t) (h p T : ℝ) :
    IntegrableOn (fun t => f t * V.planar (d t) h p T) (Ioc (0:ℝ) 1) := by
  obtain ⟨M,_,he⟩ := V.planar_cost
  have hm := V.planar_meas hd (q:=fun _ => p) measurable_const h T
  refine (hi.norm.mul_const (M*(1+|p/h|))).mono'
    (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (he _ (hn t) h p T) (norm_nonneg _)

lemma tested_flat (hi : Integrable (fun v => |v.2|) μ)
    (hu : (∫ v, |v.2| ∂μ) ≤ 38)
    (W V : Slab) (hf : Measurable f) (hi' : IntegrableOn f (Ioc (0:ℝ) 1))
    (hx : Measurable x) (hy : Measurable y) {d : ℝ → ℝ} (hd : Measurable d)
    (hn : ∀ t, 0 ≤ d t) (h p P T R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ q : ℝ, |q-1| < ε →
      ‖∫ t in (0:ℝ)..1, f t * W.planar (chord (x t) (y t) q) h p T *
        V.planar (d t) h P R‖ ≤ B) :
    ‖∫ t in (0:ℝ)..1, f t * tested μ ε W (x t) (y t) h p T *
      V.planar (d t) h P R‖ ≤ 38*B := by
  have hm := V.planar_meas hd (q:=fun _ => P) measurable_const h R
  simp_rw [mul_right_comm (f _) _ (V.planar _ _ _ _)] at hb ⊢
  exact tested_pass hi hu W (hf.mul hm) (with_pulse V hi' hd hn _ _ _) hx hy h p T hB hb

lemma tested_pair (hi : Integrable (fun v => |v.2|) μ)
    (hu : (∫ v, |v.2| ∂μ) ≤ 38)
    (hj : Integrable (fun v => |v.2|) ν) (hv : (∫ v, |v.2| ∂ν) ≤ 38)
    (W V : Slab) (hf : Measurable f) (hi' : IntegrableOn f (Ioc (0:ℝ) 1))
    (hx : Measurable x) (hy : Measurable y) (hX : Measurable X) (hY : Measurable Y)
    (h p P T R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ q : ℝ, |q-1| < ε → ∀ Q : ℝ, |Q-1| < η →
      ‖∫ t in (0:ℝ)..1, f t * W.planar (chord (x t) (y t) q) h p T *
        V.planar (chord (X t) (Y t) Q) h P R‖ ≤ B) :
    ‖∫ t in (0:ℝ)..1, f t * tested μ ε W (x t) (y t) h p T *
      tested ν η V (X t) (Y t) h P R‖ ≤ 38*(38*B) := by
  have hm := tested_meas μ ε W hx hy h p T
  obtain ⟨c,_,hc⟩ := tested_cost W
  have hi'' : IntegrableOn (fun t => f t * tested μ ε W (x t) (y t) h p T) (Ioc (0:ℝ) 1) := by
    refine (hi'.norm.mul_const (c*(1+|p/h|))).mono'
      (hi'.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc hi hu _ _ _ _ _ _) (norm_nonneg _)
  apply tested_pass hj hv V (hf.mul hm) hi'' hX hY h P R (by positivity)
  intro Q hQ
  exact tested_flat hi hu W V hf hi' hx hy (d:=fun t => chord (X t) (Y t) Q)
    (by unfold chord;fun_prop) (fun t => chord_nonneg ..) h p P T R hB
    (fun q hq => hb q hq Q hQ)
end Polygon.CornerRate.Sector.Radial
