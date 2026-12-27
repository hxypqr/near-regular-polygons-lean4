import Polygon.OrbitWordParamConeRadialLocalized

/-! # Chord localization for the exact physical pulse under arbitrary radial stretches -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}


open Metric CornerRate.Sector
variable (L : Beam N)

def spectrum (z : space N) (x y : Plane) :=
  Radial.angles (Tail.Fan.delta z L.edge)
    (azimuth (centerFrame z L.edge x)) (azimuth (centerFrame z L.edge y))

instance spectrum_sFinite (z : space N) (x y : Plane) : SFinite (L.spectrum z x y) :=
  Radial.angles_sFinite ..

lemma spectrum_support (z : space N) (x y : Plane) : ∀ᵐ v ∂L.spectrum z x y, -1 ≤ v.1 :=
  Radial.angles_support ..

lemma spectrum_mass (G : Tail.Fan.NormalData K z) (hd : Tail.Fan.delta z L.edge ≤ π/2)
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) :
    Integrable (fun v => |v.2|) (L.spectrum z x y) ∧
      (∫ v, |v.2| ∂L.spectrum z x y) ≤ 38 := by
  have hu := (in_sector G L.edge x).mp (interior_mono (body_sector G L.edge) hx)
  have hv := (in_sector G L.edge y).mp (interior_mono (body_sector G L.edge) hy)
  have hδ := G.gap L.edge
  exact Radial.angles_mass ⟨hδ.1,hd⟩ (azimuth_data hδ hu).2.1 (azimuth_data hδ hv).2.1

def nearPulse (W : Slab) (z : space N) (x y : Plane) (ε r s h p t : ℝ) :=
  ∫ v in Radial.near ε, Radial.response W (r*dist x (point (L.edge+1) z))
    (s*dist y (point (L.edge+1) z)) h p t v ∂L.spectrum z x y

theorem near_pulse {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ W : Slab, a+b-d < W.lo → W.hi < a+b+d →
      ∀ c : ℝ, 0 < c → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {z : space N} {K : Body}, Tail.Fan.NormalData K z → Tail.Fan.delta z L.edge ≤ π/2 →
      ∀ x ∈ interior K.pts, ∀ y ∈ interior K.pts, ∀ r : ℝ, 0 < r → ∀ s : ℝ, 0 < s →
      r*dist x (point (L.edge+1) z) ∈ closedBall a d →
      s*dist y (point (L.edge+1) z) ∈ closedBall b d →
      ∀ h : ℝ, 0 < h → ∀ p : ℝ, c ≤ |p| → ∀ t : ℝ,
        ‖L.actual W z (L.stretch z r x) (L.stretch z s y) h p t -
          L.nearPulse W z x y ε r s h p t‖ ≤ C*h^k := by
  obtain ⟨d,hd,hh⟩ := Radial.localized ha hb he
  refine ⟨d,hd,fun W hl hu c hc k => ?_⟩
  obtain ⟨C,hC,hf⟩ := hh W hl hu c hc k
  refine ⟨C,hC,fun {z K} G hd x hx y hy r hr s hs hu hv h hh p hp t => ?_⟩
  have hw := (in_sector G L.edge x).mp (interior_mono (body_sector G L.edge) hx)
  have hw' := (in_sector G L.edge y).mp (interior_mono (body_sector G L.edge) hy)
  have hδ := G.gap L.edge
  rw [L.actual_radial W G hx hy hr hs]
  exact hf _ ⟨hδ.1,hd⟩ _ (azimuth_data hδ hw).2.1 _ (azimuth_data hδ hw').2.1
    _ hu _ hv h hh p hp t

end Beam

end Polygon.Transfer.NormalForm.Sectors
