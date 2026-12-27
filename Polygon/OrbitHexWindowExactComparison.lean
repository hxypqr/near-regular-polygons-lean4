import Polygon.OrbitHexWindowExactOrder

/-! # The finite comparison after exact hexagon orbit identification

Every summand in the remaining signed sum carries a unique cyclic
position and one of the 48 reference circuits. Its moving action, linear
variation and signed flux are those of that marked circuit. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan

variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors}

def HexModels (Y : Mesh P) (r : ℝ) (Z : Slab) (σ : Accuracy P) (η : ℝ)
    (U : Y.Anchors) : Prop :=
  let M := Hexagon.Physical.family (trials_pos j)
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, ∀ l ∈ Y.stationarySheets S w (U S w),
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ hl : l ∈ sheets e T X,
      let G := CornerPlan.plan e T X hl
      (∀ i ∈ G.cuts, X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) ∧
      ∃ hc : G.cuts.card = 3, ∃! p : Fin 3 × Fin 48, ∃ D v,
        HexRealization hc R j D v ∧ M.circuits p.2 = recenter D p.1 ∧
        (D.legs (p.1+1)).length 0 = Hexagon.Packet.segment j 1 ∧
        M.length p.2 = Shear.ArmRecord.phaseLength (label hc) v ∧
        M.first p.2 = Shear.ArmRecord.first (label hc) v ∧ M.W p.2 = flux hc v

theorem ThreeVisits.models (H : ThreeVisits Y r Z σ η U) (ht : P.t+P.t < 3/4) :
    HexModels Y r Z σ η U := by
  intro S w hw l hl
  obtain ⟨ha,ho,hc,⟨D,⟨v,he⟩,hu⟩⟩ := H.physical ht S w hw l hl
  obtain ⟨p,hp,_⟩ := he.model hR (elapsed_sum S)
  refine ⟨ha,ho,hc,p,⟨D,v,he,hp⟩,?_⟩
  rintro q ⟨D',v',he',hq⟩
  have hh : D' = D := hu D' ⟨v',he'⟩
  subst D'
  have hl' : totalLength D.legs 0 = baseLength (trials j) := by
    rw [←elapsed_sum (P:=P) S,←CornerPlan.duration hc,totalLength]
    exact Finset.sum_congr rfl fun i _ => (he.exact i).time
  exact (physical_order hR j D he.physical hl').unique ⟨hq.1,hq.2.1⟩ ⟨hp.1,hp.2.1⟩

def HexModelComparison (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, let M := Hexagon.Physical.family (trials_pos j)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Subdivision hn hR (baseLength (trials j))),
      P.t + P.t < δ → ∀ r : ℝ, 0 < r →
      ∃ (ρ : Accuracy P) (ε : ℝ), (∀ S e X, Reference P r S e X → 0 < ρ S e X) ∧ 0 < ε ∧
      ∀ (η : ℝ) (Y : Mesh P) (Z : Slab) (σ : Accuracy P) (U : Y.Anchors)
        (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
        (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) →
        0 < η → η < ε → 4 * Y.ε ≤ r → Y.ShortPair Z η → Z.Supported →
        Confined Y.A P.radius (P.t+P.t) Z → Mesh.InBand (adjusted M hc) D η →
        RefinesMixed P r ρ σ → Y.Placed r Z σ η U → ThreeVisits Y r Z σ η U →
        HexModels Y r Z σ η U →
        (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
          ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) →
        (∀ (x : space 6) (k : ℕ) (q : ℝ), q ≤ k → Rate q (fun h s =>
          M.unscaled C hn hR h (s • x) - Y.truncatedTrace 3 r F Z σ η U (adjusted M hc) D x k h s)) →
        ∀ x, Y.TruncatedComparison M r F Z σ η U hc D x

theorem HexModelComparison.truncated (H : HexModelComparison hn hR) :
    HexTruncated hn hR := by
  intro j
  obtain ⟨δ,hδ,hp⟩ := H j
  refine ⟨min δ (3/4),lt_min hδ (by norm_num),?_⟩
  intro P ht r hr
  obtain ⟨hd,ht'⟩ := lt_min_iff.mp ht
  obtain ⟨ρ,ε,hρ,hε,hu⟩ := hp P hd r hr
  refine ⟨ρ,ε,hρ,hε,?_⟩
  intro η Y Z σ U F C D hc hs hη hη' hy hz hv hi hb ha hU H₃
  exact hu η Y Z σ U F C D hc hs hη hη' hy hz hv hi hb ha hU H₃ (H₃.models ht')

theorem HexModelComparison.expansion (H : HexModelComparison hn hR) :
    Hexagon.Packet.Expansion hn hR := H.truncated.expansion

end Polygon.Transfer.NormalForm.Sectors

namespace Polygon
open Transfer.NormalForm.Sectors

theorem near_hexagon_of_model_comparison {R : Body} (hR : Regular 6 R)
    (H : HexModelComparison (by decide) hR) :
    Rigidity 6 R ∧ Stability 6 R (1 / (6:ℝ)) :=
  near_hexagon_of_truncation hR H.truncated

end Polygon

