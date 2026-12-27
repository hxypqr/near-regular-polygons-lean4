import Polygon.OrbitHexWaveSommerfeldSlotRegion

/-! Expression of the pruned sum as localized oscillatory integrals
in the independent site and frequency variables. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

namespace Mesh
variable (Y : Mesh P) {r : ℝ} {Z : Slab} {V : Y.SlotRegions} {C D : Cutoff}

def restricted (r : ℝ) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (V : Y.SlotRegions) (C D : Cutoff) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.surviving r Z (F E),
      ∫ z in {z : CycleSpace (F E).degree | z.1 ∈ V (F E) w},
        Y.slotField Z C D x h s (F E) w z

theorem pruned_restrict (H : Y.Encloses r Z V)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      Y.pruned r F Z C D x h s = Y.restricted r F Z V C D x h s := by
  filter_upwards [Y.slot_restrict Z C D x] with h he s hs
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun E _ =>
    congrArg ((-1:ℂ)^(S \ E).card * ·) (Finset.sum_congr rfl fun w hw => ?_)
  exact (he s hs (F E) w _ (H _ w hw)).2

theorem restricted_rate {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    (H : Y.Encloses r Z V) {x : space N} {q : ℝ}
    (he : Rate q (fun h s => bandTrace (domain hn hR x h s) C h
      (Spectral.U (domain hn hR x h s) L) - Y.pruned r F Z C D x h s)) :
    Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
      Y.restricted r F Z V C D x h s) := by
  obtain ⟨M,hm⟩ := he
  refine ⟨M,?_⟩
  filter_upwards [hm,Y.pruned_restrict H F C D x] with h ha hb s hs
  rw [← hb s hs]
  exact ha s hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors

