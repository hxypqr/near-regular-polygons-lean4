import Polygon.OrbitHexWaveSommerfeldTwinArrival

/-! The full mixed term is negligible whenever two true corner labels
are consecutive. This includes all other physical pulses of the word. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

namespace Mesh
open CornerPlan

theorem twins_rapid {η : ℝ} (H : Surrounds D C) (hc : Y.Centered S w X d)
    (hw : w ∈ Y.surviving r Z S) (hη : 0 < η) (hb : InBand C D η)
    (hs : Y.ShortPair Z η) (hd : η < d) (ht : P.t+P.t < 1/2)
    (hm : TwinControl hn hR (Y.A.edge ∘ w) (elapsed P S) X d)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hi : i ∈ (plan _ _ _ hl).cuts) (hj : i+1 ∈ (plan _ _ _ hl).cuts)
    (x : space N) (q : ℝ) :
    Rate q (Y.mixedValue Z C D x S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) l) := by
  obtain ⟨ε,δ,hδ,hb',hp,he⟩ := hm i (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj)
  have hn' := hs.narrow hd.le S w X
  have hh := he _ _ (hn' i).1 (hn' i).2 (hn' (i+1)).1 (hn' (i+1)).2
    _ (Y.fine.smooth.smooth (w i)) (Y.fine.smooth.support (w i))
  exact mixed_twins_rate H hc hw (hη.trans hd) (hb.mono hd.le) ht hl hi hj hp hb'
    hδ le_rfl hh x q

end Mesh
end Polygon.Transfer.NormalForm.Sectors

