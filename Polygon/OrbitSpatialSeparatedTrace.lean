import Polygon.OrbitSpatialSlotDichotomy

/-! # A single observation band for every schedule and every admissible reflection -/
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

open Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice
open scoped ContDiff
variable {k : ℕ}


def SeparatedSlots (Y : Mesh P) (r : ℝ) (Z : Slab) (ρ : Accuracy P) (η : ℝ)
    (C D : Cutoff) :=
  ∀ S, ∀ w ∈ Y.surviving r Z S, Y.MeetsTip r ρ η S w ∨ Y.DirectSlot Z C D S w

theorem separated_trace (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {m j : ℕ} [NeZero m] {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (M : CircuitFamily N m j)
    (hL : 0 < ∑ i, B.length i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR (∑ i, B.length i), P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          SeparatedSlots Y r Z ρ η (adjusted M hc) D ∧
          ∀ (x : space N) (q : ℝ), Rate q (fun h s =>
            bandTrace (domain hn hR x h s) (adjusted M hc) h
              (Spectral.U (domain hn hR x h s) (∑ i, B.length i)) -
              Y.pruned r F Z (adjusted M hc) D x h s) := by
  obtain ⟨P,hp,r,hr,hf⟩ := resolved_trace h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨σ,hσ,hs⟩ := direct_accuracy h₅ B M.order hr ρ hρ
  obtain ⟨η,Y,Z,F,hη,hη',hy,hu,hz,hc,hv,he⟩ := hf σ
    (fun S e X h => (hσ S e X h).1) ε hε
  obtain ⟨C,D,ha,hb,hb'⟩ := thin_band M hη
  refine ⟨η,Y,Z,F,C,D,ha,hb,hη,hη',hy,hu,hz,hc,hb',?_,he (adjusted_away M ha) hb⟩
  exact fun _ _ hw => Mesh.slot_dichotomy hη hu hb' hs (fun S e X h => (hσ S e X h).2) hv hw

end Polygon.Transfer.NormalForm.Sectors

