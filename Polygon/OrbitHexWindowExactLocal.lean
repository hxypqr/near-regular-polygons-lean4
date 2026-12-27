import Polygon.OrbitHexWindowExactPointwise
import Polygon.OrbitHexWindowExactWeighted

/-! # The local conditions remaining for the near-regular hexagon

One uniform rate per individual finite-symbol image suffices, together
with a coverage check on each erased schedule. Alternatively the rates
may be checked before integrating in time and frequency. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

namespace HexModels
variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {H : HexModels Y r Z σ η U} {hc : Away C}

/-- A sufficient pointwise version of the local comparison. -/
theorem of_densities {a : ∀ E, Weights Y (F E)}
    (ha : H.Basepoints F a) (hk : target 3 ≤ k)
    (hf : let M := Hexagon.Physical.family (trials_pos j)
      ∀ E, Isolated E → ∀ w ∈ Y.tipSlots r Z σ η (F E),
        ∀ l ∈ Y.stationarySheets (F E) w (U (F E) w),
        ImageDensity j (H.tag (F E) w l).2 C x (a E w l)
          (Y.hexImage U Z (adjusted M hc) D x (F E) w l k)) :
    H.LocalComparison F hc D x := by
  refine ⟨_,k,hk,ha.coverage,?_⟩
  intro E he w hw l hl
  exact (hf E he w hw l hl).rate (ha.summable E he w hw l hl)

end HexModels

def HexImageComparison (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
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
        ∀ H : HexModels Y r Z σ η U,
        (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
          ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) →
        (∀ (x : space 6) (k : ℕ) (q : ℝ), q ≤ k → Rate q (fun h s =>
          M.unscaled C hn hR h (s • x) - Y.truncatedTrace 3 r F Z σ η U (adjusted M hc) D x k h s)) →
        ∀ x, H.LocalComparison F hc D x

theorem HexImageComparison.model (H : HexImageComparison hn hR) : HexModelComparison hn hR := by
  intro j
  obtain ⟨δ,hδ,hp⟩ := H j
  refine ⟨δ,hδ,?_⟩
  intro P ht r hr
  obtain ⟨ρ,ε,hρ,hε,hu⟩ := hp P ht r hr
  refine ⟨ρ,ε,hρ,hε,?_⟩
  intro η Y Z σ U F C D hc hs hη hη' hy hz hv hi hb ha hU H₃ hm hsh he x
  exact (hu η Y Z σ U F C D hc hs hη hη' hy hz hv hi hb ha hU H₃ hm hsh he x).truncated H₃

theorem HexImageComparison.expansion (H : HexImageComparison hn hR) :
    Hexagon.Packet.Expansion hn hR := H.model.expansion

end Polygon.Transfer.NormalForm.Sectors

namespace Polygon
open Transfer.NormalForm.Sectors

theorem near_hexagon_of_image_comparison {R : Body} (hR : Regular 6 R)
    (H : HexImageComparison (by decide) hR) :
    Rigidity 6 R ∧ Stability 6 R (1 / (6:ℝ)) :=
  near_hexagon_of_model_comparison hR H.model

end Polygon

