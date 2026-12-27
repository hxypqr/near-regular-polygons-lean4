import Polygon.OrbitHexWaveSommerfeldSlotPi
import Polygon.OrbitSpatialTwoTimes

/-! A formula for the global spectral trace with no spatial basis
or intermediate operator products in the answer. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {L : ℝ}

theorem two_times_expanded (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab)
        (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)),
        Y.ε < η ∧ (∀ i, ¬ Y.nearTip r i → ∀ x ∈ Y.A.supports i, InteriorCut N (r/2) x) ∧
        Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
        P.t-η < Y.W.lo ∧ Y.W.hi < P.t+η ∧ P.t+P.t-η < Z.lo ∧ Z.hi < P.t+P.t+η ∧
        ∀ {C D : Cutoff}
          (_hc : Away C) (_hd : Surrounds D C) (x : space N) (q : ℝ),
          Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
            Y.expanded r F Z C D x h s) := by
  obtain ⟨P,hp,r,hr,he⟩ := two_times h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,fun η hη => ?_⟩
  obtain ⟨Y,Z,F,hY,hh,hZ,hc,h₁,h₂,h₃,h₄,hF⟩ := he η hη
  refine ⟨Y,Z,F,hY,hh,hZ,hc,h₁,h₂,h₃,h₄,?_⟩
  intro C D hu hd x q
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  obtain ⟨M,hM⟩ := hF b hu hd x q
  refine ⟨M,?_⟩
  filter_upwards [hM,Y.merged_expansion b r F hc hu hd.away x] with h hA hB s hs
  rw [← hB s hs]
  exact hA s hs

end Polygon.Transfer.NormalForm.Sectors

