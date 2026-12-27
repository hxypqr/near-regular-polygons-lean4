import Polygon.OrbitWordParamConeOperator
import Polygon.OrbitWordParamConeJoint
import Polygon.OrbitHexWaveRegionCone
import Polygon.OrbitWordParamConeRegionRoutes

/-! # The exact physical retarded wave on every moving sector -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Finset Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N k r d : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily N r k} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}

theorem center_preserving (z : space N) (i : Fin N) :
    MeasurePreserving (centerFrame z i) volume volume := by
  rw [show centerFrame z i = (Region.axes (theta z i) (point (i+1) z) : Plane → Plane) by
    funext x
    unfold centerFrame Region.polarFrame
    rw [sub_eq_add_neg]
    rfl]
  exact Region.preserving _

namespace Setup
variable (S : Setup hn hR hc B)

def pulsePair (z : space N) (i : Fin S.mesh.count) (v g : Ambient) : ℝ → ℂ :=
  Sector.pairing (Tail.Fan.delta z (S.mesh.edge i)) (centerFrame z (S.mesh.edge i))
    ((S.mesh.m i).multiplier v) g

theorem pulse_actual :
    ∀ᶠ z in 𝓝 (0:space N), ∀ i (v g : Ambient), Integrable g volume →
      S.pulsePair z i v g =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
        (fun t => Region.observer g
          (Angle.Sommerfeld.anti (fun s => (S.wedgeAt z i).wave (S.mesh.m i) s v) t)) := by
  filter_upwards [Tail.Fan.normal_data hn hR] with z hz i v g hg
  exact (S.wedgeAt z i).retarded_eq (hz.gap (S.mesh.edge i)) (center_preserving z (S.mesh.edge i))
    (kernel_standard hz (S.mesh.edge i)) (S.maskBall i) S.positive v g hg

def pulsePiece (z : space N) (h : ℝ) (i : Fin S.mesh.count) :=
  Region.explicitWindow (Tail.Fan.delta z (S.mesh.edge i)) (centerFrame z (S.mesh.edge i))
    (S.mesh.m i) S.surrounds.away h S.radius S.time

theorem pulse_window :
    ∀ᶠ z in 𝓝 (0:space N), ∀ h, S.pulsePiece z h = S.piece z h := by
  filter_upwards [Tail.Fan.normal_data hn hR] with z hz h
  funext i
  exact (S.wedgeAt z i).retarded_window (hz.gap (S.mesh.edge i))
    (center_preserving z (S.mesh.edge i)) (kernel_standard hz (S.mesh.edge i))
    (S.maskBall i) S.positive S.positive S.surrounds.away h S.time

def pulseStep (z : space N) (h : ℝ) (i : Fin S.mesh.count) :=
  restrictTo (body hn hR z) (S.pulsePiece z h i)

def pulseRoute (x : space N) (h s : ℝ) (p : S.Route) :=
  bandTrace (domain hn hR x h s) (adjusted B hc) h
    (((List.ofFn p).map (S.pulseStep (h • s • x) h)).prod)

open Classical in
def pulseBlock (x : space N) (c : S.Assignment d) (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ p with c p = i ∧ ¬ S.forbidden p, S.pulseRoute x h s p

theorem pulse_formula (x : space N) (c : S.Assignment d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i,
      S.liveBlock x c i h s = S.pulseBlock x c i h s := by
  classical
  filter_upwards [Cone.along_arc x S.pulse_window] with h hh s hs i
  have he : S.pulseStep (h • s • x) h = S.waveStep (h • s • x) h := by
    funext i
    rw [pulseStep,hh s hs h,waveStep]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sectorRoute,stages,pulseRoute,he]

theorem pulse_split (x : space N) (c : S.Assignment d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      S.sectorTrace x h s =
        (∑ i, S.pulseBlock x c (.inl i) h s) + ∑ i, S.pulseBlock x c (.inr i) h s := by
  filter_upwards [S.live_split x c,S.pulse_formula x c] with h hh he s hs
  simp only [hh s hs,he s hs]

end Setup
end Polygon.Transfer.NormalForm.Sectors
