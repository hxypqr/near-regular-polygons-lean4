import Polygon.OrbitAngleSector

/-! # Rotational reduction of the damped bridge trace -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set Tangential Erosion Construction ProbabilityTheory
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def rotate (θ : ℝ) : Pair →L[ℝ] Pair := ContinuousLinearMap.rotation θ

lemma rotation_preserving (θ : ℝ) : MeasurePreserving (rotate θ) bridge.μ bridge.μ := by
  haveI := standardReal_spec.gaussian
  exact ⟨(rotate θ).measurable,IsGaussian.map_rotation_eq_self standardReal_spec.mean_path θ⟩

lemma face_rotation (δ θ : ℝ) (p : Pair) (u : T) :
    face δ (planar (rotate θ p) u) = face (θ+δ) (planar p u) := by
  simp [face,planar_apply,xy_zero,xy_one,rotate,ContinuousLinearMap.rotation_apply,
    cos_add,sin_add]
  ring

lemma maximum_rotation (δ θ : ℝ) (p : Pair) :
    maximum δ (rotate θ p) = maximum (θ+δ) p := by
  change sSup (face δ '' range (pin (planar (rotate θ p)))) =
    sSup (face (θ+δ) '' range (pin (planar p)))
  rw [← range_comp,← range_comp]
  have he : (face δ) ∘ pin (planar (rotate θ p)) = (face (θ+δ)) ∘ pin (planar p) := by
    funext u
    change face δ (planar (rotate θ p) u - u.val • planar (rotate θ p) endpoint) =
      face (θ+δ) (planar p u - u.val • planar p endpoint)
    rw [map_sub,map_smul,map_sub,map_smul,face_rotation,face_rotation]
  rw [he]

lemma survivor_rotation (δ θ : ℝ) : survivor δ θ = survivor δ 0 := by
  funext z
  let A := {p : Pair | maximum 0 p ≤ z.1 ∧ maximum δ p ≤ z.2}
  have hm : MeasurableSet A :=
    (measurableSet_le (support_measurable compact 0) measurable_const).inter
      (measurableSet_le (support_measurable compact δ) measurable_const)
  have he : {p : Pair | maximum θ p ≤ z.1 ∧ maximum (θ+δ) p ≤ z.2} =
      rotate θ ⁻¹' A := by
    ext p
    simp [A,maximum_rotation]
  unfold survivor jointCDF
  rw [zero_add,he,Measure.real_def,Measure.real_def,
    (rotation_preserving θ).measure_preimage hm.nullMeasurableSet]

def SectorTrace : Prop := ∀ δ ∈ Ioo 0 π, ∀ t > 0,
  transform δ 0 t =
    sin δ * (π/(sinh (2*t) * (exp (2*(Angles.ratio δ*t)) - 1)))

theorem SectorTrace.law (h : SectorTrace) : SectorLaw := by
  intro δ hd θ t ht
  rw [transform,survivor_rotation δ θ]
  exact h δ hd t ht

theorem SectorTrace.classical (h : SectorTrace) : ClassicalPolygon := h.law.classical

end CornerRate.Angle
end Polygon
