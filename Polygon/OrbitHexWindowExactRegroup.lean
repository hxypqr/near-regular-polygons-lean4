import Polygon.OrbitHexWindowExactMass
import Polygon.OrbitHexWindowExactTag

/-! # Regrouping finite symbols by their actual circuit labels -/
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

abbrev Mesh.SheetTimes (Y : Mesh P) (S : Window.Schedule (P.n+1)) :=
  Y.SlotWord S → (Fin (S.degree+1) → Beam.Image) → ℝ

def HexModels.totalTime (H : HexModels Y r Z σ η U) (S : Window.Schedule (P.n+1))
    (d : Y.SheetTimes S) (i : Fin 48) :=
  ∑ w ∈ Y.tipSlots r Z σ η S, ∑ l ∈ Y.stationarySheets S w (U S w),
    if (H.tag S w l).2 = i then d w l else 0

theorem HexModels.regroup (H : HexModels Y r Z σ η U) (S : Window.Schedule (P.n+1))
    (d : Y.SheetTimes S) (f : Fin 48 → ℂ) :
    (∑ w ∈ Y.tipSlots r Z σ η S, ∑ l ∈ Y.stationarySheets S w (U S w),
      d w l • f (H.tag S w l).2) = ∑ i, H.totalTime S d i • f i := by
  simp only [HexModels.totalTime,Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [ite_smul]

def hexDensity (j : Fin 12) (C : Cutoff) (x : space 6) (i : Fin 48) (h s : ℝ) : ℂ :=
  let M := Hexagon.Physical.family (trials_pos j)
  let D := M.circuits i
  stationaryTerm 2 h (D.W • profile C (flightShift D M.L h (s • x)))

def HexModels.ImageRates (H : HexModels Y r Z σ η U) (S : Window.Schedule (P.n+1))
    (d : Y.SheetTimes S) (hc : Away C) (D : Cutoff) (x : space 6) (k : ℕ) :=
  let M := Hexagon.Physical.family (trials_pos j)
  ∀ w ∈ Y.tipSlots r Z σ η S, ∀ l ∈ Y.stationarySheets S w (U S w),
    Rate (target 3) (fun h s =>
      Y.hexImage U Z (adjusted M hc) D x S w l k h s -
      d w l • hexDensity j C x (H.tag S w l).2 h s)

theorem HexModels.ImageRates.schedule (hv : ThreeVisits Y r Z σ η U)
    {H : HexModels Y r Z σ η U} {d : Y.SheetTimes S} {hc : Away C}
    (hr : H.ImageRates S d hc D x k) :
    let M := Hexagon.Physical.family (trials_pos j)
    Rate (target 3) (fun h s =>
      (∑ w ∈ Y.tipSlots r Z σ η S,
        Y.truncatedLeading 3 U Z (adjusted M hc) D x S w k h s) -
      ∑ i, H.totalTime S d i • hexDensity j C x i h s) := by
  let M := Hexagon.Physical.family (trials_pos j)
  let f := fun w l h s => Y.hexImage U Z (adjusted M hc) D x S w l k h s -
      d w l • hexDensity j C x (H.tag S w l).2 h s
  have hh (w) (hw : w ∈ Y.tipSlots r Z σ η S) :=
    Rate.sum (Y.stationarySheets S w (U S w)) (f w) (hr w hw)
  obtain ⟨A,hA⟩ := Rate.sum _ _ hh
  refine ⟨A,?_⟩
  filter_upwards [hA] with h ht s hs
  have he := ht s hs
  simp only [f,Finset.sum_sub_distrib] at he
  rw [H.regroup S d (fun i => hexDensity j C x i h s)] at he
  have he' (w) (hw : w ∈ Y.tipSlots r Z σ η S) :=
    hv.image_sum hw (adjusted M hc) D x k h s
  rw [Finset.sum_congr rfl he']
  exact he

end Polygon.Transfer.NormalForm.Sectors

