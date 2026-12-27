import Polygon.CapacityFrameEnergy
import Polygon.StrictSpace
import Polygon.CapacityTraceEnergy

/-! The two components of the derivative of a localized vertical
extension give its energy identity in the whole-plane L² space.
The support rectangle and the measure bound are explicit. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

def box (r d : ℝ) := Ioo (edge-r) (edge+r) ×ˢ Ioo (0:ℝ) d

variable {r d L : ℝ} {c v : Plane} {w : Strict.Vector} {z : ℝ → ℝ}

lemma box_meas (r d : ℝ) : MeasurableSet (box r d) := measurableSet_Ioo.prod measurableSet_Ioo

lemma box_vol (hr : 0 < r) (d : ℝ) :
    (volume.prod volume) (box r d) = ENNReal.ofReal (2*r*d) := by
  rw [box,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,sub_zero,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ edge + r - (edge - r))]
  ring_nf

def Columns (w : Strict.Vector) (c v : Plane) (z : ℝ → ℝ) (r d L : ℝ) : Prop :=
  ∃ p q l : ℝ × ℝ → ℝ, ∀ᵐ y ∂volume.prod volume,
    (y ∉ box r d → w (frame c v y) = 0) ∧
    (y ∈ box r d → |p y| ≤ L ∧ |q y| ≤ L ∧ |l y| ≤ L ∧
      w (frame c v y) =
        (p y * z y.1 + q y * deriv z y.1) • turn v - (l y * z y.1) • v)

lemma field_norm (w : Strict.Vector) (c : Plane) (hv : ‖v‖ = 1) :
    ‖w‖^2 = ∫ y, ‖w (frame c v y)‖^2 ∂volume.prod volume := by
  obtain ⟨hm,he⟩ := frame_volume c hv
  rw [hm.integral_comp he (fun p => ‖w p‖^2),← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem Columns.energy (h : Columns w c v z r d L) (hv : ‖v‖ = 1) (hr : 0 < r)
    (hre : r < edge) (hd : 0 < d) (hL : d ≤ L) : ExtensionEnergy z r L (‖w‖^2) := by
  obtain ⟨p,q,l,hh⟩ := h
  let ρ := (volume.prod volume).restrict (box r d)
  have he : ρ univ = ENNReal.ofReal (2*r*d) := by
    unfold ρ
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,box_vol hr d]
  refine ⟨ρ,p,q,l,⟨by rw [he]; exact ENNReal.ofReal_lt_top⟩,?_,?_,?_⟩
  · rw [Measure.real,he,ENNReal.toReal_ofReal (by positivity)]
    unfold edge at hre
    exact (mul_le_of_le_one_left hd.le (by linarith : 2*r ≤ 1)).trans hL
  · filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem (box_meas r d)] with y hy hy'
    obtain ⟨hp,hq,hl,_⟩ := hy.2 hy'
    refine ⟨?_,hp,hq,hl⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hy'.1.1,hy'.1.2]
  rw [field_norm w c hv]
  unfold ρ
  rw [← integral_indicator (box_meas r d)]
  apply integral_congr_ae
  filter_upwards [hh] with y hy
  by_cases h : y ∈ box r d
  · rw [indicator_of_mem h,(hy.2 h).2.2.2,norm_axes hv]
  rw [indicator_of_notMem h,hy.1 h,norm_zero,zero_pow (by decide : 2 ≠ 0)]

end Polygon.Capacity.Side
