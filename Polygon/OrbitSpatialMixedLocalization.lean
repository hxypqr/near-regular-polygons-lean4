import Polygon.OrbitSpatialMixedTrace

/-! # Localized trace up to internal stationarity with arbitrary prescribed tolerances -/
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


theorem mixed_localization (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {m j : ℕ} [NeZero m] {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (M : CircuitFamily N m j)
    (hL : 0 < ∑ i, B.length i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR (∑ i, B.length i), P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (σ : Accuracy P) (U : Y.Anchors) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          RefinesMixed P r ρ σ ∧ Y.Placed r Z σ η U ∧
          ∀ (x : space N) (q : ℝ), Rate q (fun h s =>
            bandTrace (domain hn hR x h s) (adjusted M hc) h
              (Spectral.U (domain hn hR x h s) (∑ i, B.length i)) -
              Y.mixedTrace r F Z σ η U (adjusted M hc) D x h s) := by
  obtain ⟨P,hp,r,hr,hf⟩ := corner_trace h₅ hn hR B M hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨σ,ha⟩ := mixed_accuracy h₅ hr ρ hρ
  obtain ⟨η,Y,Z,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,he⟩ :=
    hf σ (fun S e X h => (ha S e X h).1) _ (lt_min hε (half_pos (P.pos.trans P.short)))
  obtain ⟨U,hU⟩ := Mesh.place_tips h₅ hr ha hu (lt_min_iff.mp hη').2
  refine ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,(lt_min_iff.mp hη').1,hy,hu,hz,hh,hb,ha,hU,fun x q => ?_⟩
  simpa only [sub_add_sub_cancel] using (he x q).add (hU.estimate ha H hη hb hu F x q)

end Polygon.Transfer.NormalForm.Sectors

