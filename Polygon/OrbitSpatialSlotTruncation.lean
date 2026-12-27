import Polygon.OrbitSpatialAngularTruncation
import Polygon.OrbitSpatialRestrictedOperators

/-! # A local operator criterion for the unwanted full spatial integrals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

namespace Mesh
variable {m : ℕ} {Y : Mesh P} {Z : Slab} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}

def SlotTruncation (Y : Mesh P) (m : ℕ) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    Angular.Truncation m h B (List.ofFn (Y.restrictedOp Z C D (h • s • x) h S w))

theorem SlotTruncation.rate {x : space N} (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (H : Y.SlotTruncation m Z C D x S w) :
    Rate (target m) (fun h s => Y.slotIntegral Z C D x h s S w) := by
  obtain ⟨B,hb,ht⟩ := H
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  refine ⟨Angular.majorant (m-3) B,?_⟩
  filter_upwards [ht,Y.slotIntegral_eq Z hz hc hd x,Cone.along_arc x Y.fine.valid,
    Cone.along_arc x (normal_data hn hR),self_mem_nhdsWithin] with h hg he hv ho hh s hs
  rw [he s hs S w b,slotFactors,← restricted_trace b (hv s hs) (ho s hs) hz hc hd hh w]
  refine (hg s hs).bound b hh hb ?_
  intro T hT
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hT
  have ha : Angular.IntegralOp (Y.slotOp (h • s • x) Z C D h (S.label i,w i)) :=
    ⟨_,Y.slot_kernels (hv s hs) (ho s hs) hz hc hd hh (S.label i,w i)⟩
  exact ha.restrict _ _

end Mesh
end Polygon.Transfer.NormalForm.Sectors
