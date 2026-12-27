import Polygon.OrbitSectorRadialEvents
import Polygon.BridgeWindows

/-! # Actual endpoint direction and the radial finite-dimensional laws -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma Z_looped (γ : Other) (t : Time) :
    Z ((0,γ.1),γ.2) t = Radial.eval (Radial.looped γ) t := by
  change WithLp.toLp 2 (Cameron.loop (planar (0,γ.1)) t 1,Cameron.loop (planar γ.2) t) = _
  apply Radial.ext
  · change Cameron.loop (planar (0,γ.1)) t 1 = scalarLoop γ.1 t
    simp [Cameron.loop,pin,scalarLoop_apply,planar_apply,xy_one,show endpoint = finish from rfl]
  · change Cameron.loop (planar γ.2) t 0 =
      xy (scalarLoop γ.2.1 t) (scalarLoop γ.2.2 t) 0
    simp [Cameron.loop,pin,scalarLoop_apply,planar_apply,xy_zero,show endpoint = finish from rfl]
  change Cameron.loop (planar γ.2) t 1 = xy (scalarLoop γ.2.1 t) (scalarLoop γ.2.2 t) 1
  simp [Cameron.loop,pin,scalarLoop_apply,planar_apply,xy_one,show endpoint = finish from rfl]

lemma transverse_pinned (ε r : ℝ) (γ : Other) (t : Time) :
    transverseHeight ε (γ,r) t =
      ‖Radial.pinned 1 (ε • axis) (ε • point (cosine ε r)) (Radial.looped γ) t‖ := by
  change ‖Z ((0,γ.1),γ.2) t + ε • ((1-t.val) • axis+t.val • point (cosine ε r))‖ = _
  rw [Z_looped,Radial.pinned,sqrt_one,one_smul,add_comm]
  congr 1
  module

theorem transverse_window (ε : ℝ) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) :
    radialLaw.real (transverseHeight ε ⁻¹' window I S) =
      ∫ r, Radial.loops.real (Radial.events 1 (ε • axis) (ε • point (cosine ε r)) I S) ∂uniform := by
  haveI : IsGaussian standardReal := standardReal_spec.gaussian
  haveI : IsProbabilityMeasure otherLaw := by unfold otherLaw standard; infer_instance
  have hs : MeasurePreserving Prod.swap (uniform.prod otherLaw) radialLaw :=
    Measure.measurePreserving_swap
  have hE := (transverse_meas ε) (measurable_window hm I)
  rw [← hs.measureReal_preimage hE.nullMeasurableSet,Scalar.prob_prod (hs.measurable hE)]
  apply integral_congr_ae
  filter_upwards with r
  rw [← Radial.looped_law.measureReal_preimage
    (Radial.measurable_events _ _ _ _ hm).nullMeasurableSet]
  congr 1
  ext γ
  change (∀ t ∈ I, transverseHeight ε (γ,r) t ∈ S t) ↔
      ∀ t ∈ I, ‖Radial.pinned 1 (ε • axis) (ε • point (cosine ε r)) (Radial.looped γ) t‖ ∈ S t
  simp only [transverse_pinned]

end Hinge.Tent.FourBridge
end Polygon
