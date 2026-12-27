import Polygon.Basic

/-! # An integrable two-variable layer cake -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open MeasureTheory Set Filter Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def jointTail (μ : Measure Ω) (f g : Ω → ℝ) (z : ℝ × ℝ) :=
  μ.real {ω | z.1 < f ω ∧ z.2 < g ω}

def jointCDF (μ : Measure Ω) (f g : Ω → ℝ) (z : ℝ × ℝ) :=
  μ.real {ω | f ω ≤ z.1 ∧ g ω ≤ z.2}

lemma joint_eq {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (z : ℝ × ℝ) :
    jointTail μ f g z = jointCDF μ f g z - 1 +
      μ.real {ω | z.1 < f ω} + μ.real {ω | z.2 < g ω} := by
  let S := {ω | z.1 < f ω}
  let T := {ω | z.2 < g ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hf
  have ht : MeasurableSet T := measurableSet_lt measurable_const hg
  have he : {ω | f ω ≤ z.1 ∧ g ω ≤ z.2} = (S ∪ T)ᶜ := by
    ext ω; simp [S,T]
  have hm := measureReal_union_add_inter (μ:=μ) (s:=S) ht
  rw [jointCDF,he,probReal_compl_eq_one_sub (hs.union ht)]
  change μ.real (S ∩ T) = 1 - μ.real (S ∪ T) - 1 + μ.real S + μ.real T
  linarith

lemma layer_cake {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ ω, 0 ≤ f ω) (hq : ∀ ω, 0 ≤ g ω)
    (hi : Integrable (fun ω => f ω * g ω) μ) :
    let ν : Measure ℝ := volume.restrict (Ioi 0)
    Integrable (jointTail μ f g) (ν.prod ν) ∧
    (∫ z, jointTail μ f g z ∂(ν.prod ν)) = ∫ ω, f ω * g ω ∂μ := by
  intro ν
  let A (ω : Ω) := (Iio (f ω)) ×ˢ (Iio (g ω))
  let T (p : Ω × ℝ × ℝ) := (A p.1).indicator (1 : ℝ × ℝ → ℝ) p.2
  have hm : Measurable T := by
    change Measurable ({p : Ω × ℝ × ℝ | p.2.1 < f p.1 ∧ p.2.2 < g p.1}.indicator
      (1 : Ω × ℝ × ℝ → ℝ))
    exact measurable_one.indicator
      ((measurableSet_lt measurable_snd.fst (hf.comp measurable_fst)).inter
        (measurableSet_lt measurable_snd.snd (hg.comp measurable_fst)))
  have ha (ω) : (ν.prod ν).real (A ω) = f ω*g ω := by
    rw [measureReal_prod_prod,measureReal_restrict_apply measurableSet_Iio,
      measureReal_restrict_apply measurableSet_Iio,Iio_inter_Ioi,Iio_inter_Ioi,
      Real.volume_real_Ioo,Real.volume_real_Ioo,sub_zero,sub_zero,
      max_eq_left (hp ω),max_eq_left (hq ω)]
  have hb (ω) : (∫ z, T (ω,z) ∂(ν.prod ν)) = f ω*g ω :=
    (integral_indicator_one (μ:=ν.prod ν) (measurableSet_Iio.prod measurableSet_Iio)).trans (ha ω)
  have ht : Integrable T (μ.prod (ν.prod ν)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with ω
      change Integrable ((A ω).indicator (fun _ => (1:ℝ))) (ν.prod ν)
      unfold A
      rw [integrable_indicator_iff (measurableSet_Iio.prod measurableSet_Iio)]
      apply integrableOn_const
      rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Iio,
        Measure.restrict_apply measurableSet_Iio,Iio_inter_Ioi,Iio_inter_Ioi,
        Real.volume_Ioo,Real.volume_Ioo]
      all_goals finiteness
    apply hi.congr
    filter_upwards with ω
    rw [← hb ω]
    apply integral_congr_ae
    filter_upwards with z
    exact (Real.norm_of_nonneg (show 0 ≤ T (ω,z) by simp [T,indicator]; split <;> simp)).symm
  have hc : jointTail μ f g = fun z => ∫ ω, T (ω,z) ∂μ := by
    funext z
    exact (integral_indicator_one (μ:=μ) ((measurableSet_lt measurable_const hf).inter
      (measurableSet_lt measurable_const hg))).symm
  rw [hc]
  refine ⟨ht.integral_prod_right,?_⟩
  rw [← integral_prod_symm T ht,integral_prod T ht]
  exact integral_congr_ae (Eventually.of_forall hb)

end CornerRate.Angle
end Polygon
