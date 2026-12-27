import Polygon.OrbitCylinderTemplates
import Polygon.OrbitShearAlignAll

/-! # Constructing the mirror catalog from the physical integer tests -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark OrbitMark.Closing Order
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {h₅ : 5 ≤ n} {h₆ : n ≠ 6}

theorem CylinderData.catalogs (h : CylinderData h₅ h₆ hn hR) : TwistCatalogs hn hR := by
  obtain ⟨D,A,P,hr,hW⟩ := h
  apply IntegerStrings.catalogs
  intro d hd hdn
  let z := Fin.last (4*(d*n)+2)
  refine ⟨0,loops h₅ true 0,{b | templates n d b}, many_templates h₅ h₆ d,?_⟩
  intro b hb
  obtain ⟨T,hc,hj,ht⟩ := hb
  let F := T.rowLabels P h₅ h₆ hr
  have hz : T.chord z = true := by simp [hc,chordAt,z]
  have hs (i : Fin (4*(d*n)+3)) (hi : i ≠ z) : T.chord i = false := by
    simp [hc,chordAt,show i ≠ Fin.last (4*(d*n)+2) from hi]
  have hu : Nonempty (IntegerStrings hn hR d (F z).b (F z).j (F z).word) := by
    refine IntegerStrings.of_all h₅ hd F hz hs
      (fun i hi => T.row_strip P h₅ h₆ hr hn i (hs i hi)) ?_
    intro k O hk hg hi ha
    exact T.integer_twists P h₅ h₆ hr O hk _ hg (hW d hd hdn T hc hj O hk hg ⟨hi,ha⟩)
  have he : (F z).word = loops h₅ true 0 := by
    rw [show (F z).word = _ from T.row_chord P h₅ h₆ hr z hz,hj]
  have h₁ : (F z).j = 0 := congrFun hj z
  have h₂ : (F z).b = b := congrFun ht z
  rwa [he,h₁,h₂] at hu

end Polygon.Transfer.Shear.Core

