import Polygon.OrbitWordParamConeContinuity
import Polygon.OrbitWordParamConeScaling
import Polygon.OrbitWordParamConeJoint
import Polygon.OrbitWordParamConeRegionRoutes

/-! # Single-sector reconstruction along an arbitrary marked family -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Setup
open Real Filter Topology MeasureTheory Finset Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N k r d : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily N r k} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}
    (S : Setup hn hR hc B)

def expansion (z : space N) (i : Fin S.mesh.count) (a : ℝ) (x y : Plane) : ℝ :=
  Sector.besselSeries (Tail.Fan.delta z (S.mesh.edge i)) a
    (centerFrame z (S.mesh.edge i) x) (centerFrame z (S.mesh.edge i) y)

/-- Actual waves, tested by the entire family of Gaussian averages. -/
theorem verified :
    ∀ᶠ z in 𝓝 (0 : space N), ∀ i v,
      Region.Response (S.expansion z i) (S.mesh.m i) v
        (fun s => (S.wedgeAt z i).wave (S.mesh.m i) s v) := by
  filter_upwards [Tail.Fan.normal_data hn hR,S.heat] with z hz hh i v
  have h := (S.wedgeAt z i).response (S.maskBall i) S.positive v
  refine ⟨h.1,h.2.1,h.2.2.1,fun a ha => ?_⟩
  simpa only [expansion,Sector.besselSeries_eq (hz.gap (S.mesh.edge i)) ha] using hh i a ha v

theorem wave_formula :
    ∀ᶠ z in 𝓝 (0 : space N), ∀ i v t,
      (S.wedgeAt z i).wave (S.mesh.m i) t v =
        Recovery.response (S.expansion z i) (S.mesh.m i) v t := by
  filter_upwards [S.verified] with z hz i v t
  exact (congrFun (Recovery.response_eq (hz i v)) t).symm

def finitePiece (z : space N) (h : ℝ) (i : Fin S.mesh.count) (n : ℕ) (v : Ambient) :=
  Recovery.filtered (Recovery.heat (S.expansion z i) (S.mesh.m i) v)
    S.surrounds.away h S.radius S.time n

theorem piece_limit :
    ∀ᶠ z in 𝓝 (0 : space N), ∀ h i (u : ℕ → Ambient) (v : Ambient),
      Tendsto u atTop (𝓝 v) →
      Tendsto (fun n => S.finitePiece z h i n (u n)) atTop (𝓝 (S.piece z h i v)) := by
  filter_upwards [S.verified] with z hz h i u v hu
  rw [S.piece_eq]
  exact Recovery.filter_varying (W := (S.wedgeAt z i).wave (S.mesh.m i))
    (hz i) ((S.wedgeAt z i).wave_bound (S.maskBall i) S.positive)
    hu S.surrounds.away h S.radius S.time

def finiteStep (z : space N) (h : ℝ) (i : Fin S.mesh.count) (n : ℕ)
    (v : Mass (body hn hR z)) : Mass (body hn hR z) :=
  (closed (body hn hR z)).orthogonalProjectionOnto (S.finitePiece z h i n v.val)

def finiteStages (z : space N) (h : ℝ) (l : List (Fin S.mesh.count)) (n : ℕ)
    (v : Mass (body hn hR z)) : Mass (body hn hR z) :=
  l.foldr (fun i u => S.finiteStep z h i n u) v

theorem stages_limit :
    ∀ᶠ z in 𝓝 (0 : space N), ∀ h l v,
      Tendsto (fun n => S.finiteStages z h l n v) atTop
        (𝓝 ((l.map (S.waveStep z h)).prod v)) := by
  filter_upwards [S.piece_limit] with z hz h l v
  induction l with
  | nil => exact tendsto_const_nhds
  | cons i l ih =>
    let K := body hn hR z
    have hi := ((closed K).subtypeL.continuous.tendsto _).comp ih
    have ht := hz h i _ _ hi
    exact ((closed K).orthogonalProjectionOnto.continuous.tendsto _).comp ht

end Polygon.Transfer.NormalForm.Sectors.Setup
