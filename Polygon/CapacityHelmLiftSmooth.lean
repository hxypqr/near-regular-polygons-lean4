import Polygon.CapacityHelmLiftDerivative

/-! At each positive radius the translated average is a smooth
convolution on the product space. -/

noncomputable section
namespace Polygon.Strict.Helm.Lift
open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

local instance : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def translate (F : Space → ℝ) (x : Plane) (p : Space) := F (p + (x,0))

lemma translate_cont {F : Space → ℝ} (hf : Continuous F) (x : Plane) :
    Continuous (translate F x) := hf.comp (continuous_id.add continuous_const)

lemma h_neg (r : ℝ) (p : Space) : h r (-p) = h r p := by
  simp [h,a,d]

lemma mean_eq {F : Space → ℝ} (x : Plane) (r : ℝ) :
    mean (translate F x) r =
      convolution F (h r) (ContinuousLinearMap.mul ℝ ℝ) volume (x,0) := by
  rw [convolution,← integral_add_right_eq_self _ (x,0)]
  apply integral_congr_ae
  filter_upwards with p
  change translate F x p * h r p = F (p + (x,0)) * h r ((x,0) - (p + (x,0)))
  rw [show ((x,(0:ℝ)) - (p + (x,0))) = -p by abel,h_neg]
  rfl

lemma mean_smooth {F : Space → ℝ} (hf : Continuous F) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x => mean (translate F x) r) := by
  simp_rw [mean_eq]
  exact ((cp_h hr).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hf.locallyIntegrable) (smooth_h r)).comp (contDiff_id.prodMk contDiff_const)

end Polygon.Strict.Helm.Lift
