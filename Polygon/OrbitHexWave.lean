import Polygon.OrbitHexWaveModes
import Polygon.OrbitHexWaveEnvelope
import Polygon.OrbitHexWaveLocal
import Polygon.OrbitHexWavePeriod

/-! The two remaining analytic tasks are separated. The continuation
bound on the compactified spectral modes is common to all the trials. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark OrbitFactor Transfer Physical

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

def Patches (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧ ∀ x, Nonempty (Local hn hR U C x)

def Expansion (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ C : Cutoff, Away C ∧ ∀ x, Remainder hn hR (trials_pos j) C x

theorem Patches.expansion (H : Patches hn hR) : Expansion hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  exact ⟨C,hc,fun x => (h x).some.remainder⟩

theorem Expansion.estimates (H : Expansion hn hR) (D : ∀ x, ModeDiscs hn hR x) :
    Estimates hn hR := by
  intro j
  obtain ⟨C,hc,h⟩ := H j
  exact ⟨C,h,fun x => (D x).loss (hc.envelope _).some⟩

theorem Expansion.bounds (H : Expansion hn hR) (D : ∀ x, ModeDiscs hn hR x) :
    Physical.Bounds hn hR := (H.estimates D).bounds

theorem Patches.bounds (H : Patches hn hR) (D : ∀ x, ModeDiscs hn hR x) :
    Physical.Bounds hn hR := H.expansion.bounds D

end Polygon.Hexagon.Packet
