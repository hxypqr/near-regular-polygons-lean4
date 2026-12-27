import Polygon.OrbitSpatialCompare

/-! # Comparison criterion involving only products in physical sector charts

The spectral side has been replaced by compact time tests on a finite
set of short closed paths. The comparison terms use the actual retarded
sector integrals at the midpoints of the selected circuits. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {m k r : ℕ} [NeZero r]

def SpatialTests (hn : 3 ≤ N) (hR : Regular N R) (hc : Away C)
    (B : CircuitFamily N (m+1) k) : Prop :=
  ∀ x : space N, ∃ (P : Subdivision hn hR B.L) (Y : Mesh P)
    (D : Cutoff) (_ : Surrounds D (adjusted B hc))
    (ρ : ℝ), 0 < ρ ∧
    ∀ A : ∀ i, Sampling (B.circuits i) C x ρ, ∃ (d : ℕ) (c : Y.Classify k d),
      (∀ i, ∃ F : LocalDensity, (A i).Tests B.L F ∧
        Remainder (m+1) hn hR (adjusted B hc) x
          (fun h s => Y.localized (adjusted B hc) D x c (.inl i) h s - average B.L (F h s))) ∧
      ∀ j, Remainder (m+1) hn hR (adjusted B hc) x (Y.localized (adjusted B hc) D x c (.inr j))

variable {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}
    {B : CircuitFamily N (m+1) k}

theorem SpatialTests.approximation (h₅ : 5 ≤ N) (hi : ∀ i, inward (B.circuits i))
    (H : SpatialTests hn hR hc B) : B.Approximation C hn hR := by
  intro x
  obtain ⟨P,Y,D,hd,ρ,hρ,he⟩ := H x
  obtain ⟨A,hA⟩ := Y.compare hd h₅ hi x hρ
  obtain ⟨d,c,hc',hd'⟩ := he A
  simpa only [Nat.cast_succ,Rate] using hA c hc' hd'

end Polygon.Transfer.NormalForm.Sectors
