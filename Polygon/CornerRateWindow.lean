import Polygon.CornerRateReflection

/-! Endpoint windows for reflected paths. Independence is used for
open sets in the whole pinned path space. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential

attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

namespace Reflection

variable (P : B.Reflection)
include P

lemma interval_mass (θ a b : ℝ) :
    L.μ.real (B.last θ ⁻¹' Ioo a b) = normalMass a b := by
  rw [normalMass,← P.terminal θ,Measure.real,Measure.real,
    Measure.map_apply (B.measurable_last θ) measurableSet_Ioo]

lemma split (θ t a b : ℝ) :
    L.μ.real ({ω | t < support (L.path ω) θ} ∩ B.last θ ⁻¹' Ioo a b) =
      L.μ.real {ω | t < support (L.path ω) θ} * normalMass a b := by
  let U := {γ | passes θ t γ}
  have hu : (fun ω => pin (B.W ω)) ⁻¹' U = {ω | t < support (L.path ω) θ} := by
    ext ω; exact B.passes_iff _ _ _
  have hm : MeasurableSet (face θ ⁻¹' Ioo a b) :=
    (face θ).continuous_of_finiteDimensional.measurable measurableSet_Ioo
  have h := P.independent.measure_inter_preimage_eq_mul U _
    (passes_open θ t).measurableSet hm
  rw [hu] at h
  have he : (fun ω => B.W ω endpoint) ⁻¹' (face θ ⁻¹' Ioo a b) =
      B.last θ ⁻¹' Ioo a b := rfl
  rw [he] at h
  rw [← P.interval_mass θ a b,Measure.real,h,ENNReal.toReal_mul]
  rfl

lemma reflect_window (θ t : ℝ) (ht : 0 < t) (a b : ℝ) (hb : b ≤ t) :
    L.μ.real (B.hits θ t ∩ B.last θ ⁻¹' Ioo a b) = normalMass (2*t-b) (2*t-a) := by
  have he : B.hits θ t ∩ (fun ω => 2*t - B.last θ ω) ⁻¹' Ioo a b =
      B.last θ ⁻¹' Ioo (2*t-b) (2*t-a) := by
    ext ω
    change (_ ∧ a < 2*t - B.last θ ω ∧ 2*t - B.last θ ω < b) ↔
      2*t-b < B.last θ ω ∧ B.last θ ω < 2*t-a
    constructor
    · rintro ⟨_,h₁,h₂⟩
      constructor <;> linarith
    rintro ⟨h₁,h₂⟩
    have h : t ≤ B.last θ ω := by linarith
    exact ⟨⟨endpoint,h⟩,by linarith,by linarith⟩
  rw [← P.interval_mass θ (2*t-b) (2*t-a),Measure.real,Measure.real,
    P.reflected θ t ht _ measurableSet_Ioo,he]

end Reflection
end Polygon.CornerRate.Motion
