import Polygon.OrbitHexWindowExactComparison

/-! # The trace at every selected hexagon length

This estimate includes the unique model, the position of its marked
arm in each summand and the exact moving phase and nonzero weight. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {R : Body}

theorem hex_model_trace (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12)
    {δ : ℝ} (hδ : 0 < δ) :
    let M := Hexagon.Physical.family (trials_pos j)
    ∃ P : Subdivision hn hR (baseLength (trials j)), P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (σ : Accuracy P) (U : Y.Anchors) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          RefinesMixed P r ρ σ ∧ Y.Placed r Z σ η U ∧ ThreeVisits Y r Z σ η U ∧
          HexModels Y r Z σ η U ∧
          (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
            ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) ∧
          ∀ (x : space 6) (k : ℕ) (q : ℝ), q ≤ k → Rate q (fun h s =>
            M.unscaled C hn hR h (s • x) -
              Y.truncatedTrace 3 r F Z σ η U (adjusted M hc) D x k h s) := by
  obtain ⟨P,hp,r,hr,hf⟩ := hex_truncated_trace hn hR j (lt_min hδ (by norm_num : (0:ℝ) < 3/4))
  obtain ⟨hd,ht⟩ := lt_min_iff.mp hp
  refine ⟨P,hd,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,hs,he⟩ := hf ρ hρ ε hε
  exact ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,hv.models ht,hs,he⟩

end Polygon.Transfer.NormalForm.Sectors

