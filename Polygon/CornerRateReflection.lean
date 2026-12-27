import Polygon.CornerRateProjection
import Polygon.CornerRateGaussian

/-! A one-dimensional Brownian reflection input. Neither bridge
maxima nor survival probabilities occur in these assumptions. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω}

local instance pathSpace : MeasurableSpace BridgePath := borel BridgePath
local instance pathBorel : BorelSpace BridgePath := ⟨rfl⟩

namespace Motion
variable (B : Motion L)

def startTime : Icc (0:ℝ) 1 := ⟨0,by simp⟩

def last (θ : ℝ) (ω : Ω) := face θ (B.W ω endpoint)

def hits (θ t : ℝ) := {ω | ∃ u, t ≤ face θ (B.W ω u)}

/-- Standard Gaussian terminal coordinates, independence of the pinned
path and endpoint, and invariance of the endpoint law on paths having
hit a fixed level under reflection about that level. -/
structure Reflection (B : Motion L) : Prop where
  start : ∀ᵐ ω ∂L.μ, B.W ω startTime = 0
  terminal : ∀ θ, L.μ.map (B.last θ) = gaussianReal 0 1
  independent : IndepFun (fun ω => pin (B.W ω)) (fun ω => B.W ω endpoint) L.μ
  reflected : ∀ θ t : ℝ, 0 < t → ∀ S : Set ℝ, MeasurableSet S →
    L.μ (B.hits θ t ∩ B.last θ ⁻¹' S) =
      L.μ (B.hits θ t ∩ (fun ω => 2*t - B.last θ ω) ⁻¹' S)

lemma path_measurable : Measurable B.W := by
  apply measurable_of_isClosed
  exact B.measurable

lemma measurable_last (θ : ℝ) : Measurable (B.last θ) := by
  have h : Continuous (fun γ : BridgePath => face θ (γ endpoint)) :=
    (face θ).continuous_of_finiteDimensional.comp (continuous_eval_const _)
  exact h.measurable.comp B.path_measurable

lemma pin_value (θ : ℝ) (ω : Ω) (u : Icc (0:ℝ) 1) :
    face θ (pin (B.W ω) u) = face θ (B.W ω u) - u.val * B.last θ ω := by
  change face θ (B.W ω u - u.val • B.W ω endpoint) = _
  rw [map_sub,map_smul,smul_eq_mul]
  rfl

def passes (θ t : ℝ) (γ : BridgePath) : Prop := ∃ u, t < face θ (γ u)

lemma passes_open (θ t : ℝ) : IsOpen {γ | passes θ t γ} := by
  unfold passes
  rw [setOf_exists]
  exact isOpen_iUnion fun u => isOpen_lt continuous_const
    ((face θ).continuous_of_finiteDimensional.comp (continuous_eval_const _))

lemma passes_iff (θ t : ℝ) (ω : Ω) :
    passes θ t (pin (B.W ω)) ↔ t < support (L.path ω) θ := by
  obtain ⟨x,hx,he,hu⟩ := support_max (B.compact ω) ⟨0,L.origin ω⟩ θ
  constructor
  · rintro ⟨u,h⟩
    exact h.trans_le (hu _ (by rw [B.bridge];exact mem_range_self u))
  intro h
  rw [B.bridge] at hx
  obtain ⟨u,rfl⟩ := hx
  exact ⟨u,h.trans_eq he.symm⟩

end Motion
end Polygon.CornerRate
