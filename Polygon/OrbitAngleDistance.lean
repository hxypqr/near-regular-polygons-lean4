import Polygon.OrbitAngleRotation
import Polygon.OrbitAnglePolar

/-! # Integration of the bridge survival law in the sector -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma measurable_survivor (δ θ : ℝ) : Measurable (survivor δ θ) := by
  haveI := bridge.prob
  have h : MeasurableSet {p : (ℝ × ℝ) × Construction.Pair |
      maximum θ p.2 ≤ p.1.1 ∧ maximum (θ+δ) p.2 ≤ p.1.2} :=
    (measurableSet_le ((support_measurable compact θ).comp measurable_snd)
      measurable_fst.fst).inter (measurableSet_le
      ((support_measurable compact (θ+δ)).comp measurable_snd) measurable_fst.snd)
  exact (measurable_measure_prodMk_left (ν:=bridge.μ) h).ennreal_toReal

lemma survivor_int {δ t : ℝ} (hd : δ ∈ Ioo 0 π) (ht : 0 < t) :
    Integrable (fun z => weight δ t z * survivor δ 0 z) quadrant := by
  haveI := bridge.prob
  apply (weight_int hd ht).norm.mono'
    ((weight_int hd ht).aestronglyMeasurable.mul (measurable_survivor δ 0).aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (show 0 ≤ survivor δ 0 z from measureReal_nonneg)]
  exact mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one

def angular (δ u : ℝ) := ∫ a in Ioo 0 (π-δ), survivor δ 0 (distances δ (a,u))

set_option maxHeartbeats 600000 in
theorem polar_transform {δ t : ℝ} (hd : δ ∈ Ioo 0 π) (ht : 0 < t) :
    transform δ 0 t = ∫ u in Ioi (0:ℝ), sin δ/2 * (exp (-(eps t*u)) * angular δ u) := by
  let G := fun z => weight δ t z * survivor δ 0 z
  let H := fun p : ℝ × ℝ => |(differential δ p).det| • G (distances δ p)
  have hm : MeasurableSet (sector δ) := measurableSet_Ioo.prod measurableSet_Ioi
  have hf (p) (hp : p ∈ sector δ) :
      HasFDerivWithinAt (distances δ) (differential δ p) (sector δ) p :=
    (distance_deriv hp.2).hasFDerivWithinAt
  have hi := distance_bij hd
  have hg : IntegrableOn G (distances δ '' sector δ) (volume.prod volume) := by
    rw [hi.image_eq,IntegrableOn,← Measure.prod_restrict]
    exact survivor_int hd ht
  have hh : Integrable H ((volume.restrict (Ioo 0 (π-δ))).prod ray) := by
    rw [ray,Measure.prod_restrict]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (volume.prod volume) hm hf hi.injOn G).mp hg
  have he := integral_image_eq_integral_abs_det_fderiv_smul
    (volume.prod volume) hm hf hi.injOn G
  rw [hi.image_eq,← Measure.prod_restrict,sector,← Measure.prod_restrict] at he
  unfold transform
  rw [he,integral_prod_symm H hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change (∫ a in Ioo 0 (π-δ), H (a,u)) = sin δ/2 * (exp (-(eps t*u)) * angular δ u)
  rw [angular,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro a _
  have hp := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  simp only [H,G,distance_det (p:=(a,u)) hu,abs_of_pos (half_pos hp),smul_eq_mul,
    weight_distances hd (p:=(a,u)) hu]

end CornerRate.Angle
end Polygon
