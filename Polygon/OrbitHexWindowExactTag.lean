import Polygon.OrbitHexWindowExactIdentified

/-! # Canonical physical labels of single finite-symbol integrals -/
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

def HexModels.tag (H : HexModels Y r Z σ η U) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (l : Fin (S.degree+1) → Beam.Image) : Fin 3 × Fin 48 :=
  if h : w ∈ Y.tipSlots r Z σ η S ∧ l ∈ Y.stationarySheets S w (U S w) then
    ((H S w h.1 l h.2).choose_spec.2.choose_spec.exists.choose)
  else (0,0)

lemma HexModels.tag_spec (H : HexModels Y r Z σ η U)
    (hw : w ∈ Y.tipSlots r Z σ η S) (hl : l ∈ Y.stationarySheets S w (U S w)) :
    let M := Hexagon.Physical.family (trials_pos j)
    let p := H.tag S w l
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ h : l ∈ sheets e T X,
      let G := CornerPlan.plan e T X h
      (∀ i ∈ G.cuts, X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) ∧
      ∃ hc : G.cuts.card = 3, ∃ D v,
        HexRealization hc R j D v ∧ M.circuits p.2 = recenter D p.1 ∧
        (D.legs (p.1+1)).length 0 = Hexagon.Packet.segment j 1 ∧
        M.length p.2 = Shear.ArmRecord.phaseLength (label hc) v ∧
        M.first p.2 = Shear.ArmRecord.first (label hc) v ∧ M.W p.2 = flux hc v := by
  simp only [HexModels.tag,dif_pos (And.intro hw hl)]
  have hm := H S w hw l hl
  exact ⟨hm.choose,hm.choose_spec.1,hm.choose_spec.2.choose,
    hm.choose_spec.2.choose_spec.exists.choose_spec⟩

def Mesh.hexImage (Y : Mesh P) (U : Y.Anchors) (Z : Slab) (C D : Cutoff)
    (x : space 6) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (l : Fin (S.degree+1) → Beam.Image) (k : ℕ) (h s : ℝ) :=
  let X := U S w
  let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
  if hs : ∀ i, i ∉ J → Y.Shielded Z S w i then
    Y.truncatedValue Z S w X J (Mesh.seriesBundle hs) l C D x (Mesh.truncationOrder S k) h s
  else 0

theorem ThreeVisits.image_sum (H : ThreeVisits Y r Z σ η U)
    (hw : w ∈ Y.tipSlots r Z σ η S) (C D : Cutoff) (x : space 6)
    (k : ℕ) (h s : ℝ) :
    Y.truncatedLeading 3 U Z C D x S w k h s = ∑ l ∈ Y.stationarySheets S w (U S w),
      Y.hexImage U Z C D x S w l k h s := by
  by_cases ha : Y.ActiveSlot U S w
  · unfold Mesh.truncatedLeading Mesh.hexImage
    by_cases he : ∀ i, i ∉ directSet (Y.A.edge ∘ w) (elapsed P S) (U S w) → Y.Shielded Z S w i
    · simp only [if_pos (H.active hw ha),dif_pos he]
    simp only [if_pos (H.active hw ha),dif_neg he,Finset.sum_const_zero]
  have he := Finset.not_nonempty_iff_eq_empty.mp ha
  simp [Mesh.truncatedLeading,he]

end Polygon.Transfer.NormalForm.Sectors

