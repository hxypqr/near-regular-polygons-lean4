import Polygon.OrbitSpatialPlacedRadial
import Polygon.OrbitRouteSparse

/-! # Classification of each mixed image kept in the measured trace -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Axis Shear.Billiard CutOrder
namespace CornerPlan

variable {m k j : ℕ} [NeZero m] {e : Fin (k+1) → Fin N}
    {T : Fin (k+1) → ℝ} {X : Fin (k+1) → Plane}

/-- The word lengths and all three physical quantities are recovered at equality. -/
def Matches (F : CornerPlan e T X) (B : CircuitFamily N m j) :=
  ∃ hc : F.cuts.card = m,
    ∃ (w : Fin m → List (Fin N)) (a : Fin j),
      (∀ i, (w i).length + 1 ≤ 3*(1 + between hc i + 1)) ∧
      (∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) ((B.circuits a).legs i)) ∧
      B.length a = ArmRecord.phaseLength (label hc) w ∧
      B.first a = ArmRecord.first (label hc) w ∧
      B.W a = ArmRecord.weight (label hc) (start hc) (last hc) (length hc) w

def Classified (F : CornerPlan e T X) (R : Body) (B : CircuitFamily N m j) :=
  F.RadialChange ∨ (¬F.Varies R ∧ (m < F.cuts.card ∨ F.Matches B))

theorem classify {h₅ : 5 ≤ N} {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)} (I : IsolatedWindow h₅ hR B O)
    (hm : 3 ≤ m) (hj : 0 < j) (hg : ∀ i, (O i).legal B.F)
    {F : CornerPlan e T X} (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ i, B.length i)
    (hf : F.Located R) (hv : F.Varies R → F.RadialChange) :
    F.Classified R (Order.family O B h₅ hm hj hg) := by
  by_cases h : F.Varies R
  · exact .inl (hv h)
  refine .inr ⟨h,?_⟩
  rcases (F.count I hm ht hs hf h).lt_or_eq with hlt|he
  · exact .inl hlt
  exact .inr ⟨he.symm,identify I hm hj hg he.symm hs hf h⟩

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
