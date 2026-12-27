import Polygon.OrbitSpatialExactPair
import Polygon.OrbitSpatialExactDiagonal

/-! # Two free coordinates and the normal variables as a product measure -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory MeasurableEquiv
variable {k : ℕ}
abbrev TailVector (k : ℕ) := Fin k → ℝ

section
variable {A B C D : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]

theorem prod_change {e : A ≃ᵐ B} {f : C ≃ᵐ D}
    [SFinite (volume : Measure A)] [SFinite (volume : Measure C)]
    (he : MeasurePreserving e) (hf : MeasurePreserving f) :
    MeasurePreserving (e.prodCongr f) := he.prod hf

theorem unchanged (A : Type) [MeasureSpace A] : MeasurePreserving (MeasurableEquiv.refl A) :=
  MeasurePreserving.id volume

theorem swap_preserving [SFinite (volume : Measure A)] [SFinite (volume : Measure B)] :
    MeasurePreserving (MeasurableEquiv.prodComm : A × B ≃ᵐ B × A) := Measure.measurePreserving_swap

def extract : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  prodAssoc.trans <| ((MeasurableEquiv.refl A).prodCongr
    (prodAssoc.symm.trans <| (prodComm.prodCongr (MeasurableEquiv.refl D)).trans prodAssoc)).trans
    prodAssoc.symm

set_option maxHeartbeats 700000 in
theorem extract_preserving [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [SFinite (volume : Measure C)] [SFinite (volume : Measure D)] :
    MeasurePreserving (extract (A:=A) (B:=B) (C:=C) (D:=D)) :=
  by
    have h₁ := volume_preserving_prodAssoc (α₁:=A) (β₁:=B) (γ₁:=C × D)
    have h₂ := volume_preserving_prodAssoc (α₁:=B) (β₁:=C) (γ₁:=D)
    have h₃ := prod_change (swap_preserving (A:=B) (B:=C)) (unchanged D)
    have h₄ := volume_preserving_prodAssoc (α₁:=C) (β₁:=B) (γ₁:=D)
    have h₅ := volume_preserving_prodAssoc (α₁:=A) (β₁:=C) (γ₁:=B × D)
    exact h₁.trans ((prod_change (unchanged A) ((h₂.symm _).trans (h₃.trans h₄))).trans (h₅.symm _))

end

def splitTime (k : ℕ) : Vector k ≃ᵐ ℝ × TailVector k :=
  (gaps k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (piFinSuccAbove (fun _ => ℝ) 0)

def splitFreq (k : ℕ) : Vector k ≃ᵐ ℝ × TailVector k :=
  (offsets k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (piFinSuccAbove (fun _ => ℝ) 0)

def split (k : ℕ) : Vector k × Vector k ≃ᵐ (ℝ × ℝ) × TailVector k × TailVector k :=
  ((splitTime k).prodCongr (splitFreq k)).trans extract

theorem split_preserving (k : ℕ) : MeasurePreserving (split k) := by
  have ha : MeasurePreserving (gaps k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv :=
    anchor_preserving forward
  have hb : MeasurePreserving (offsets k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv :=
    anchor_preserving (p:=fun _ => 0) (fun i => Fin.succ_pos i)
  have hc := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  exact (prod_change (ha.trans hc) (hb.trans hc)).trans extract_preserving

theorem split_apply (u q : Vector k) :
    split k (u,q) = ((u 0,q 0),fun i => gaps k u i.succ,fun i => offsets k q i.succ) := by
  change ((gaps k u 0,offsets k q 0),fun i => gaps k u ((0:Fin (k+1)).succAbove i),
    fun i => offsets k q ((0:Fin (k+1)).succAbove i)) = _
  simp only [gaps_zero,offsets_zero,Fin.zero_succAbove]

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
