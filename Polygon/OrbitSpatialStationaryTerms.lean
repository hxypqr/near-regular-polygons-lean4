import Polygon.OrbitSpatialStationaryTrace
import Polygon.OrbitSpatialStrictTrace
import Polygon.OrbitSpatialResolvedPlan

/-! # Only stationary terms remain at the smooth anchors -/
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

open Shear Shear.Axis CornerPlan
variable {m j : ℕ} [NeZero m] {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)}


def StationaryTerms (Y : Mesh P) (r : ℝ) (Z : Slab) (σ : Accuracy P) (η : ℝ)
    (U : Y.Anchors) (M : CircuitFamily N m j) :=
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, ∀ l ∈ Y.stationarySheets S w (U S w),
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ hl : l ∈ sheets e T X,
      let G := CornerPlan.plan e T X hl
      G.Located R ∧ ¬G.RadialChange ∧ ¬G.Varies R ∧
      (∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts) ∧
      (m < G.strictCuts.card ∨ G.Leading R M)

theorem ResolvedTerms.stationary {Y : Mesh P} {Z : Slab} {σ : Accuracy P}
    {η : ℝ} {U : Y.Anchors} {M : CircuitFamily N m j}
    (h : ResolvedTerms Y r Z σ η U M) : StationaryTerms Y r Z σ η U M := by
  classical
  intro S w hw l hl
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hl
  obtain ⟨hh,hd,hv⟩ := h S w hw l ha
  exact ⟨hh,hd,hb hh,Or.resolve_left hv (hb hh)⟩

end Polygon.Transfer.NormalForm.Sectors

