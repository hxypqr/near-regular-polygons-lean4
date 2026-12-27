import Polygon.OrbitSectorGrid
import Polygon.OrbitSectorRadialRecursion

/-! # Orthogonal invariance of the joint radial observations -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Radial
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma g_rotation (Q : Space ≃ₗᵢ[ℝ] Space) (h : ℝ) (u v : Space) :
    g h (Q u-Q v) = g h (u-v) := by
  rw [g,← map_sub,Q.norm_map]
  rfl

lemma integral_rotation (Q : Space ≃ₗᵢ[ℝ] Space) (f : Space → ℝ)
    {U : Set ℝ} (hm : MeasurableSet U) :
    (∫ w in {w : Space | ‖w‖ ∈ U}, f w) =
      ∫ w in {w : Space | ‖w‖ ∈ U}, f (Q w) := by
  have hs : MeasurableSet {w : Space | ‖w‖ ∈ U} := measurable_norm hm
  rw [← integral_indicator hs,← integral_indicator hs]
  conv_lhs => rw [← Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with w
  classical
  change (if ‖Q w‖ ∈ U then f (Q w) else 0) = (if ‖w‖ ∈ U then f (Q w) else 0)
  simp only [Q.norm_map]

theorem rotation (I : Finset Time) (hi : ∀ t ∈ I, t ∈ Ioo start finish)
    {h : ℝ} (hh : 0 < h) (u v : Space) {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t))
    (Q : Space ≃ₗᵢ[ℝ] Space) :
    loops.real (events h (Q u) (Q v) I S) = loops.real (events h u v I S) := by
  revert h u v S
  refine grid_induction (P:=fun I => ∀ {h : ℝ}, 0 < h → ∀ u v : Space, ∀ {S : Time → Set ℝ},
    (∀ t, MeasurableSet (S t)) →
    loops.real (events h (Q u) (Q v) I S) = loops.real (events h u v I S)) ?_ ?_ I hi
  · intro h hh u v S hm
    rw [measure_empty,measure_empty]
  intro c J _ ih h hh u v S hm
  have hp : 0 < g h (u-v) := by unfold g; positivity
  apply mul_left_cancel₀ hp.ne'
  conv_lhs => rw [← g_rotation Q,recurse_real c hh _ _ J hm,integral_rotation Q _ (hm c.point)]
  rw [recurse_real c hh u v J hm]
  apply integral_congr_ae
  filter_upwards with w
  rw [g_rotation,g_rotation,ih (mul_pos hh c.hb) w v (S:=S ∘ c.after) (fun _ => hm _)]

end Hinge.Tent.FourBridge.Radial
end Polygon
