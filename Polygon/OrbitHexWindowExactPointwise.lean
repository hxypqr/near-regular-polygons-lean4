import Polygon.OrbitHexWindowExactCoverage

/-! # Reduction of the unsigned coverage condition to individual basepoints -/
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

abbrev Weights (Y : Mesh P) (S : Window.Schedule (P.n+1)) :=
  Y.SlotWord S → (Fin (S.degree+1) → Beam.Image) → ℝ → ℝ

def times (a : Weights Y S) : Y.SheetTimes S :=
  fun w l => ∫ t in Icc 0 (baseLength (trials j)), a w l t

theorem totalTime_integral (H : HexModels Y r Z σ η U) (a : Weights Y S)
    (ha : ∀ w ∈ Y.tipSlots r Z σ η S, ∀ l ∈ Y.stationarySheets S w (U S w),
      IntegrableOn (a w l) (Icc 0 (baseLength (trials j)))) (i : Fin 48) :
    H.totalTime S (times a) i = ∫ t in Icc 0 (baseLength (trials j)),
      H.totalTime S (fun w l => a w l t) i := by
  let L := baseLength (trials j)
  let f := fun w l t => if (H.tag S w l).2 = i then a w l t else 0
  have hi (w) (hw : w ∈ Y.tipSlots r Z σ η S) (l)
      (hl : l ∈ Y.stationarySheets S w (U S w)) : IntegrableOn (f w l) (Icc 0 L) := by
    by_cases h : (H.tag S w l).2 = i
    · simpa only [f,if_pos h] using ha w hw l hl
    simp [f,h]
  change _ = ∫ t in Icc 0 L, ∑ w ∈ Y.tipSlots r Z σ η S,
    ∑ l ∈ Y.stationarySheets S w (U S w), f w l t
  rw [integral_finsetSum]
  swap
  · exact fun w hw => integrable_finsetSum _ (hi w hw)
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [integral_finsetSum _ (hi w hw)]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : (H.tag S w l).2 = i <;> simp [f,h,times,L]

variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {H : HexModels Y r Z σ η U} {a : ∀ E, Weights Y (F E)}

structure Basepoints (H : HexModels Y r Z σ η U)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (a : ∀ E, Weights Y (F E)) : Prop where
  summable : ∀ E, Isolated E → ∀ w ∈ Y.tipSlots r Z σ η (F E),
    ∀ l ∈ Y.stationarySheets (F E) w (U (F E) w),
      IntegrableOn (a E w l) (Icc 0 (baseLength (trials j)))
  cover : ∃ (b : CornerCutoff 6 r) (X : Fin 48 → ℝ → Fin (P.n+1) → Plane),
    ∀ i, ContinuousOn (X i) (Icc 0 (baseLength (trials j))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 (baseLength (trials j))), Clear 6 r (X i t)) ∧
      ∀ E, Isolated E → ∀ᵐ t ∂volume.restrict (Icc 0 (baseLength (trials j))),
        H.totalTime (F E) (fun w l => a E w l t) i = b.exterior E (X i t)

theorem Basepoints.coverage (ha : H.Basepoints F a) :
    H.Coverage F (fun E => times (a E)) := by
  obtain ⟨b,X,hX⟩ := ha.cover
  refine ⟨b,X,fun i => ⟨(hX i).1,(hX i).2.1,fun E he => ?_⟩⟩
  rw [H.totalTime_integral _ (ha.summable E he)]
  exact integral_congr_ae ((hX i).2.2 _ he)

end HexModels
end Polygon.Transfer.NormalForm.Sectors

