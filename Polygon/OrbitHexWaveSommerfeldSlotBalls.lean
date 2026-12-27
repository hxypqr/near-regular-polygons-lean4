import Polygon.OrbitHexWaveSommerfeldSlotRestriction
import Polygon.OrbitSpatialRepresented

/-! An actual flight configuration on the undeformed polygon supplies
the center of each integration ball. The radii may depend on it. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {r : ℝ} {Z : Slab}

namespace Mesh

variable (Y : Mesh P)

abbrev SlotCenters := ∀ S : Window.Schedule (P.n+1), Y.SlotWord S → SlotSites S

def slotBalls
    (ρ : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) → SlotSites S → ℝ)
    (X : Y.SlotCenters) : Y.SlotRegions :=
  fun S w => Metric.ball (X S w) (ρ S (Y.A.edge ∘ w) (X S w))

theorem slot_centers
    {ρ : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) → SlotSites S → ℝ}
    (H : Represented Y r Z ρ) :
    ∃ X : Y.SlotCenters, Y.Encloses r Z (Y.slotBalls ρ X) ∧
      ∀ S, ∀ w ∈ Y.surviving r Z S, Reference P r S (Y.A.edge ∘ w) (X S w) := by
  classical
  choose f hf using H
  let X : Y.SlotCenters := fun S w => if hw : w ∈ Y.surviving r Z S then f S w hw else 0
  refine ⟨X,fun S w hw x hx => ?_,fun S w hw => ?_⟩
  · simp only [slotBalls,X,dif_pos hw,Metric.mem_ball]
    exact (hf S w hw).2 x hx
  simpa only [X,dif_pos hw] using (hf S w hw).1

end Mesh

theorem represented_integrals (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) →
        (Fin (S.degree+1) → Plane) → ℝ, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab)
          (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (X : Y.SlotCenters),
          4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
          Y.Encloses r Z (Y.slotBalls ρ X) ∧
          (∀ S, ∀ w ∈ Y.surviving r Z S, Reference P r S (Y.A.edge ∘ w) (X S w)) ∧
          ∀ {C D : Cutoff} (_ : Away C) (_ : Surrounds D C) (x : space N) (q : ℝ),
            Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
              Y.restricted r F Z (Y.slotBalls ρ X) C D x h s) := by
  obtain ⟨P,hp,r,hr,he⟩ := represented_trace h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro ρ hρ η hη
  obtain ⟨Y,Z,F,hε,hs,hZ,hz,hc,hF⟩ := he ρ hρ η hη
  obtain ⟨X,hX,hB⟩ := Y.slot_centers hc
  refine ⟨Y,Z,F,X,hε,hs,hZ,hz,hX,hB,?_⟩
  intro C D hu hd x q
  exact Y.restricted_rate hX (hF hu hd x q)

end Polygon.Transfer.NormalForm.Sectors

