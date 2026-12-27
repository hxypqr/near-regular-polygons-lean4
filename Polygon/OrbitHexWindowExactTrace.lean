import Polygon.OrbitHexWindowExactDirect
import Polygon.OrbitSpatialLeadingTrace

/-! # The observed hexagon trace has only three-corner stationary terms

The estimate is uniform along each fixed segment of marked deformations.
The observation and spatial subdivision are chosen before that segment.
No estimate on a four-corner product is needed for this reduction. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan

variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors}

def ThreeVisits (Y : Mesh P) (r : ℝ) (Z : Slab) (σ : Accuracy P) (η : ℝ)
    (U : Y.Anchors) :=
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, ∀ l ∈ Y.stationarySheets S w (U S w),
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ hl : l ∈ sheets e T X,
      let G := CornerPlan.plan e T X hl
      G.Located R ∧ ¬G.Varies R ∧ (∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts) ∧
        ∃ hc : G.cuts.card = 3,
          (∃! f : Equiv.Perm (Fin 3), ∀ i, length hc (f i) = Hexagon.Packet.segment j i) ∧
          Function.Injective (length hc) ∧ Pairwise fun i k =>
            (length hc i + length hc k)^2 ∉ Hexagon.Radical.base

theorem Mesh.Placed.three_visits (hp : Y.Placed r Z σ η U) (hr : 0 < r)
    (ht : P.t + P.t < 3/8) : ThreeVisits Y r Z σ η U := by
  classical
  intro S w hw l hl
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hl
  obtain ⟨hh,hd,hv⟩ := hp.radial hr hw ha
  have hn' := mt hv (hb hh)
  exact ⟨hh,hd,hn',fun _ hi => sparse_elapsed (by decide) hd hn' ht hi,
    hex_three hR (elapsed_pos S) (elapsed_sum S) hd hn'⟩

theorem ThreeVisits.active (H : ThreeVisits Y r Z σ η U) {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} (hw : w ∈ Y.tipSlots r Z σ η S) (ha : Y.ActiveSlot U S w) :
    (Y.anchorCuts U S w).card = 3 := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨_,_,_,_,hc,_⟩ := H S w hw l hl
  exact hc

theorem ThreeVisits.excess (H : ThreeVisits Y r Z σ η U) (C D : Cutoff) (x : space 6) :
    Y.ExcessBounds 3 r Z σ η U C D x := by
  intro S w hw ha A hA hnum
  have h := (Finset.card_le_card hA).trans_eq (H.active hw ha)
  omega

theorem ThreeVisits.trace (H : ThreeVisits Y r Z σ η U)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (C D : Cutoff)
    (x : space 6) (h s : ℝ) :
    Y.stationaryTrace r F Z σ η U C D x h s = Y.leadingTrace 3 r F Z σ η U C D x h s := by
  classical
  have he (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (hw : w ∈ Y.tipSlots r Z σ η S) :
      Y.stationarySum Z C D x S w (U S w) h s = Y.leadingValue 3 U Z C D x S w h s := by
    rw [Mesh.leadingValue]
    split
    · rfl
    next hc =>
      have hh := mt (H.active hw) hc
      rw [Mesh.ActiveSlot,Finset.not_nonempty_iff_eq_empty] at hh
      rw [Mesh.stationarySum,hh,Finset.sum_empty]
  unfold Mesh.stationaryTrace Mesh.leadingTrace
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_congr rfl (he (F E))]

theorem hex_leading_trace (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12)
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
          ∀ (x : space 6) (q : ℝ), Rate q (fun h s =>
            M.unscaled C hn hR h (s • x) -
              Y.leadingTrace 3 r F Z σ η U (adjusted M hc) D x h s) := by
  have h₅ : 5 ≤ 6 := by decide
  obtain ⟨P,hp,r,hr,hf⟩ := hex_corner_trace hn hR j (lt_min hδ (by norm_num : (0:ℝ) < 3/8))
  have ht := (lt_min_iff.mp hp).2
  refine ⟨P,(lt_min_iff.mp hp).1,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨τ,hτ,hτ'⟩ := radial_accuracy (fun _ _ _ _ =>
    radial_control h₅ (by linarith : P.t + P.t < 1/2)) ρ hρ
  obtain ⟨σ,ha⟩ := mixed_accuracy h₅ hr τ (fun S e X h => (hτ S e X h).1)
  obtain ⟨η,Y,Z,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,he⟩ := hf σ
    (fun S e X h => (ha S e X h).1) _ (lt_min hε (half_pos (P.pos.trans P.short)))
  obtain ⟨U,hU⟩ := Mesh.place_tips h₅ hr ha hu (lt_min_iff.mp hη').2
  have hv := hU.three_visits hr ht
  refine ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,(lt_min_iff.mp hη').1,hy,hu,hz,hh,hb,?_,hU,hv,?_⟩
  · intro S e X h
    obtain ⟨hd,hle,rest⟩ := ha S e X h
    exact ⟨hd,hle.trans_le (hτ S e X h).2,rest⟩
  intro x q
  simpa only [sub_add_sub_cancel,hv.trace] using
    ((he x q).add (hU.estimate ha H hη hb hu F x q)).add
      (hU.stationary_estimate hr ha hτ' H hb hu F x q)

end Polygon.Transfer.NormalForm.Sectors
