import Polygon.OrbitSpatialPlaced

/-! # The only nonstationarity left in a retained plan is radial at a corner -/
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

open Cone.Slab.Slice
open scoped ContDiff

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {x : space N} {s d : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}
    {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}

open CornerPlan
open scoped Classical

variable {η : ℝ} {ρ σ : Accuracy P}

open Shear Shear.Axis

theorem Placed.radial {U : Y.Anchors} (hp : Y.Placed r Z σ η U) (hr : 0 < r)
    (hw : w ∈ Y.tipSlots r Z σ η S) (hl : l ∈ Y.retainedSheets S w (U S w)) :
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ ha : l ∈ sheets e T X, (CornerPlan.plan e T X ha).Located R ∧
      ((CornerPlan.plan e T X ha).Varies R → (CornerPlan.plan e T X ha).RadialChange) := by
  obtain ⟨hx,_,_,_,hd⟩ := hp S w hw
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hl
  have hv := hd _ ha
  exact ⟨ha,hv,fun h => (hv.changes hr hx.1 h).resolve_left (hb ha)⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors

