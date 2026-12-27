import Polygon.CornerRateLargeDeviation

/-! Construct the erosion law directly from a Gaussian random path and
the diagonal heat-kernel identity. Survival is an open condition on a
base point and a continuous path simultaneously. -/

noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory ShapeRate
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

open Erosion

def trace (W : Ω → BridgePath) := fun ω => range (pin (W ω))

lemma zero_mem (W : Ω → BridgePath) (ω : Ω) : 0 ∈ trace W ω := by
  refine ⟨endpoint,?_⟩
  change W ω endpoint - (1:ℝ) • W ω endpoint = 0
  rw [one_smul,sub_self]

lemma open_survival (K : Body) (s : ℝ) :
    IsOpen (event K s (trace id)) := by
  let S := {p : (Plane × BridgePath) × Motion.Time |
    p.1.1 + s • pin p.1.2 p.2 ∉ interior K.pts}
  have hc : Continuous (fun p : (Plane × BridgePath) × Motion.Time =>
      p.1.1 + s • pin p.1.2 p.2) := by
    have hp : Continuous (fun p : (Plane × BridgePath) × Motion.Time =>
      pin p.1.2) := continuous_pin.comp (continuous_snd.comp continuous_fst)
    fun_prop
  have hS : IsClosed S := isOpen_interior.isClosed_compl.preimage hc
  have he : (event K s (trace id))ᶜ = Prod.fst '' S := by
    ext p
    constructor
    · intro h
      change ¬ ∀ y ∈ range (pin p.2), p.1 + s • y ∈ interior K.pts at h
      push Not at h
      obtain ⟨y,⟨u,rfl⟩,hu⟩ := h
      exact ⟨(p,u),hu,rfl⟩
    rintro ⟨⟨p,u⟩,hu,rfl⟩ h
    exact hu (h _ (mem_range_self u))
  rw [← isClosed_compl_iff,he]
  exact isClosedMap_fst_of_compactSpace _ hS

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → BridgePath}

def Diagonal (μ : Measure Ω) (W : Ω → BridgePath) : Prop :=
  ∀ K s, 0 < s → scaled K s =
    ∫ x, μ.real {ω | x ∈ erode (interior K.pts) s (trace W ω)} ∂volume

def Raw.law (D : Raw μ W) (h : Diagonal μ W) : Law Ω where
  μ := μ
  prob := D.gaussian.isProbabilityMeasure
  path := trace W
  origin := zero_mem W
  measurable K s _ :=
    (measurable_fst.prodMk (D.measurable.comp measurable_snd))
      (open_survival K s).measurableSet
  diagonal := h

def Raw.pathMotion (D : Raw μ W) (h : Diagonal μ W) : Motion (D.law h) :=
  Raw.motion (L := D.law h) D (fun _ => rfl)

def Raw.direct (D : Raw μ W) (h : Diagonal μ W)
    {K : Body} {n : ℕ} (hn : 3 ≤ n) (hK : Regular n K)
    (hp : ClassicalPolygon) : Geometry n K Ω :=
  Raw.geometry (L := D.law h) D (fun _ => rfl) hn hK hp

end Polygon.CornerRate.Cameron
