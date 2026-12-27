import Polygon.OrbitSpatialSigned
import Polygon.OrbitSpatialDoubleSlot

/-! # Merging every pair of consecutive propagation steps without an intervening mask -/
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

variable {Z : Slab}

def merged (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (Z : Slab)
    (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    spatialTrace b (Window.propagate (doubleSteps Y.W Z hc hd P.t) (Y.exteriorMult r)
      (F E).cuts (domain hn hR x h s) h)

theorem merge_rate (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hz : Z.Captures (P.t+P.t)) (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.scheduleTrace b r F hc hd.away x h s -
      Y.merged b r F Z hc hd.away x h s) := by
  let f (E) h s := spatialTrace b (Y.scheduled r (F E) (domain hn hR x h s) h hc hd.away)
  let g (E) h s := spatialTrace b (Window.propagate (doubleSteps Y.W Z hc hd.away P.t)
    (Y.exteriorMult r) (F E).cuts (domain hn hR x h s) h)
  refine signed_rate f g fun E => ?_
  exact traced_rate (fun σ hσ => schedule_error hc hd Y.confined.captures hz hσ
    (Y.exteriorMult r) (F E).cuts) hn hR x b q

theorem merged_rate (H : Y.ClearMesh r) :
    ∃ F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {Z : Slab} (_ : Z.Captures (P.t+P.t))
        {C D : Cutoff} (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          Y.merged b r F Z hc hd.away x h s) := by
  obtain ⟨F,hF⟩ := Y.schedule_rate H
  refine ⟨F,?_⟩
  intro ι b Z hz C D hc hd x q
  have he := (hF b hc hd x q).add (Y.merge_rate b r F hz hc hd x q)
  simpa only [sub_add_sub_cancel] using he

end Mesh
end Polygon.Transfer.NormalForm.Sectors
