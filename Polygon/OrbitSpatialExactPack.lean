import Polygon.OrbitSpatialExactSplit

/-! # The full normal form preserves Lebesgue measure -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory MeasurableEquiv
variable {k : ℕ}

abbrev Variables (k : ℕ) := (Vector k × Vector k) × Vector k

def assemble (k : ℕ) : Vector k × TailVector k × TailVector k ≃ᵐ V k :=
  ((MeasurableEquiv.refl _).prodCongr
    (sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => ℝ)).symm).trans
    (sumPiEquivProdPi (fun _ : I k => ℝ)).symm

def pack (k : ℕ) : TailVector k × TailVector k × Vector k ≃ᵐ V k :=
  prodAssoc.symm.trans <| prodComm.trans <| (assemble k).trans
    (diagonalEquiv k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

def coordinates (k : ℕ) : Variables k ≃ᵐ (ℝ × ℝ) × V k :=
  ((split k).prodCongr (MeasurableEquiv.refl _)).trans <| prodAssoc.trans <|
   (MeasurableEquiv.refl _).prodCongr (prodAssoc.trans (pack k))

theorem assemble_preserving (k : ℕ) : MeasurePreserving (assemble k) :=
  (prod_change (unchanged (Vector k))
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin k => (volume : Measure ℝ)))).trans
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : I k => (volume : Measure ℝ)))

theorem pack_preserving (k : ℕ) : MeasurePreserving (pack k) := by
  have hd : MeasurePreserving (diagonalEquiv k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv :=
    diagonal_preserving k
  exact (volume_preserving_prodAssoc.symm _).trans <| swap_preserving.trans <|
    (assemble_preserving k).trans hd

theorem coordinates_preserving (k : ℕ) : MeasurePreserving (coordinates k) :=
  (prod_change (split_preserving k) (unchanged _)).trans <| volume_preserving_prodAssoc.trans <|
    prod_change (unchanged _) (volume_preserving_prodAssoc.trans (pack_preserving k))

theorem coordinates_apply (u p z : Vector k) :
    coordinates k ((u,p),z) =
      ((u 0,p 0),pack k (fun i => gaps k u i.succ,fun i => offsets k p i.succ,z)) := by
  change ((split k (u,p)).1,pack k ((split k (u,p)).2.1,(split k (u,p)).2.2,z)) = _
  rw [split_apply]

set_option maxHeartbeats 800000 in
theorem coordinates_Q (u p z : Vector k) :
    Q (coordinates k ((u,p),z)).2 = (∑ i, z i ^ 2)/2 + pair u p := by
  rw [coordinates_apply]
  change Q (diagonal k (assemble k (z,fun i => gaps k u i.succ,fun i => offsets k p i.succ))) = _
  rw [diagonal_Q,paired]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm (gaps k u i.succ) (offsets k p i.succ)

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
