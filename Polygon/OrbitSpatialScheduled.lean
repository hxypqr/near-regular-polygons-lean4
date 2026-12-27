import Polygon.OrbitSpatialScheduleMotion

/-! # The measured trace as an alternating sum over fixed schedules -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)


def scheduleTrace (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    spatialTrace b (Y.scheduled r (F E) (domain hn hR x h s) h hc hd)

theorem schedule_rate {r : ℝ} (H : Y.ClearMesh r) :
    ∃ F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          Y.scheduleTrace b r F hc hd.away x h s) := by
  classical
  let J := fun E : Finset (Fin (P.n+1)) => if Isolated E then E else ∅
  have hi (E) : Isolated (J E) := by
    unfold J
    split
    · assumption
    · simp [Isolated]
  choose F hF using fun E => Y.schedule_exists (J E) (hi E)
  refine ⟨F,?_⟩
  intro ι b C D hc hd x q
  obtain ⟨B,hB⟩ := Y.exterior_rate b H hc hd x q
  refine ⟨B,?_⟩
  filter_upwards [hB,eventually_all.mpr (fun E => hF E r hc hd.away x)]
    with h hb hf s hs
  have he : Y.exteriorTrace b r hc hd.away x h s = Y.scheduleTrace b r F hc hd.away x h s := by
    refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun E hE => ?_
    have ht := hf E s hs b
    rw [show J E = E from if_pos (CornerCutoff.erased_isolated hS hE)] at ht
    rw [ht]
  rw [← he]
  exact hb s hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors
