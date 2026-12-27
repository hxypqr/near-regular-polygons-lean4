import Polygon.OrbitCylinderShotTest

/-! # Catalogs for the physical trajectories -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark OrbitMark.Closing Order Axis
variable {n : ℕ} [NeZero n] {R : Body}

def ShotData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hn : 3 ≤ n) (hR : Regular n R) :=
  ∃ H : CutTable n R, ∀ (d : ℕ) (hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    T.ShotTest h₅ h₆ H hn hR (by have := Nat.mul_pos hd (show 0 < n by omega); omega)

variable {hn : 3 ≤ n} {hR : Regular n R} {h₅ : 5 ≤ n} {h₆ : n ≠ 6}

theorem ShotData.catalogs (h : ShotData h₅ h₆ hn hR) : TwistCatalogs hn hR := by
  obtain ⟨H,hw⟩ := h
  let P := (canonical h₅).edgePictures
  have hr : (canonical h₅).Reflects := canonical_reflects h₅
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
    exact T.shot_twists h₅ h₆ H (by have := Nat.mul_pos hd (show 0 < n by omega);omega) O hk hg ⟨hi,ha⟩
      (fun U hu => hw d hd hdn U (hu.1.symm.trans hc) (hu.2.1.symm.trans hj))
  have he : (F z).word = loops h₅ true 0 := by
    rw [show (F z).word = _ from T.row_chord P h₅ h₆ hr z hz,hj]
  have h₁ : (F z).j = 0 := congrFun hj z
  have h₂ : (F z).b = b := congrFun ht z
  rwa [he,h₁,h₂] at hu

end Polygon.Transfer.Shear.Core
