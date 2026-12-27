import Polygon.CornerRateWitness
import Polygon.CornerRateAction
import Polygon.CornerRateRaw
import Polygon.CornerRateWiener

/-! Schilder's upper bound on the continuous path space, and its
application to the bridge. No large-deviation principle is assumed. -/

noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory ShapeRate
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → BridgePath}

theorem Raw.schilder (D : Raw μ W) : SchilderUpper μ W := by
  haveI := D.gaussian.isGaussian_map
  intro F hF b d hb hbd h
  obtain ⟨c,hbc,hcd⟩ := exists_between hbd
  have hw : ∀ γ ∈ F, ∃ A, γ ∈ Tight.witness (μ.map W) c A := by
    intro γ hγ
    by_contra hn
    obtain ⟨v,hv,he⟩ := velocity D.kernel (hb.trans hbc) hn
    obtain ⟨hi,hj⟩ := interval v
    have hh := h γ hγ v hi hj (represented he)
    have hh' := action_le v
    nlinarith [Real.sq_sqrt (hb.trans hbc).le,norm_nonneg v]
  have hh := Tight.closed_upper D.centeredLaw hF hb hbc hw
  filter_upwards [hh] with t ht
  have hf : MeasurableSet {x : BridgePath | √(2*t) • x ∈ F} :=
    (hF.preimage (show Continuous (fun x : BridgePath => √(2*t) • x) by fun_prop)).measurableSet
  rw [Measure.real,Measure.map_apply D.measurable hf] at ht
  exact ht

open Erosion
variable {L : Law Ω}

def Raw.motion (D : Raw L.μ W) (h : ∀ ω, L.path ω = range (pin (W ω))) : Motion L where
  W := W
  measurable _ hc := D.measurable hc.measurableSet
  upper := D.schilder
  bridge := h

theorem Raw.brownian (D : Raw L.μ W) (h : ∀ ω, L.path ω = range (pin (W ω))) :
    (D.motion h).Brownian := ⟨D.gaussian,D.centered,D.second⟩

def Raw.geometry (D : Raw L.μ W) (h : ∀ ω, L.path ω = range (pin (W ω)))
    {K : Body} {n : ℕ} (hn : 3 ≤ n) (hK : Regular n K)
    (hp : ClassicalPolygon) : Geometry n K Ω :=
  wiener_geometry hn hK (D.motion h) (D.brownian h) hp

end Polygon.CornerRate.Cameron
