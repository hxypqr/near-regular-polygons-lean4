import Polygon.OrbitHexWindowExactFlux
import Polygon.OrbitHexWindowExactTruncated

/-! # The unique strict circuit and interior samples at every surviving slot -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan

namespace CornerPlan
open Shear Shear.Billiard CutOrder
variable {k : ℕ} {K : Body} {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin 6}
    {T : Fin (k+1) → ℝ} {j : Fin 12} {C : CornerPlan e T X} {hc : C.cuts.card = 3}
    {D D' : Circuit 6 3} {w w' : Fin 3 → List (Fin 6)}

theorem HexRealization.unique (hK : Regular 6 K) (h : HexRealization hc K j D w)
    (h' : HexRealization hc K j D' w') : D = D' := by
  have H := regular (by decide : 3 ≤ 6) hK
  apply circuit_ext
  funext i
  exact Billiard.unique H ((test H _).mp (h.physical i)) ((test H _).mp (h'.physical i))
    ((h.exact i).start.trans (h'.exact i).start.symm)
    ((h.exact i).departure.trans (h'.exact i).departure.symm)

theorem HexRealization.interior (hK : Regular 6 K) (h : HexRealization hc K j D w)
    {t : Fin (k+1)} (hi : t ∈ C.cuts) (ht : T t < 3/4) :
    X (previous t) ∈ interior K.pts ∧ X t ∈ interior K.pts := by
  have H := (near_tables (by decide : 5 ≤ 6) hK).self_of_nhds
  have G := (Tail.Fan.normal_data (by decide : 3 ≤ 6) hK).self_of_nhds
  rw [regular_zero _ hK] at H G
  obtain ⟨i,rfl⟩ := CutOrder.enumerate hc hi
  rw [← C.corner _ hi,cornerTime] at ht
  exact ⟨at_open_center H G ((le_add_of_nonneg_right dist_nonneg).trans_lt ht) (h.angles i).left,
    at_open_center H G ((le_add_of_nonneg_left dist_nonneg).trans_lt ht) (h.angles i).right⟩

end CornerPlan

variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors}

theorem ThreeVisits.physical (H : ThreeVisits Y r Z σ η U) (ht : P.t+P.t < 3/4)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (hw : w ∈ Y.tipSlots r Z σ η S)
    (l : Fin (S.degree+1) → Beam.Image) (hl : l ∈ Y.stationarySheets S w (U S w)) :
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ hl : l ∈ sheets e T X,
      let G := CornerPlan.plan e T X hl
      (∀ i ∈ G.cuts, X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) ∧
      ∃ hc : G.cuts.card = 3, ∃! D, ∃ v, HexRealization hc R j D v := by
  obtain ⟨hh,hd,hv,_,hc,⟨f,hf,_⟩,_⟩ := H S w hw l hl
  obtain ⟨D,v,he⟩ := hex_realization hR hd hv hc f hf
  refine ⟨hh,fun i hi => he.interior hR hi ?_,hc,D,⟨v,he⟩,?_⟩
  · unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  rintro D' ⟨v',he'⟩
  exact he'.unique hR he

end Polygon.Transfer.NormalForm.Sectors

