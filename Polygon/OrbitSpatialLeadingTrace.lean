import Polygon.OrbitSpatialExcessBound

/-! # Trace after controlling excess strict brackets -/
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


def leadingTrace (Y : Mesh P) (m : ℕ) (r : ℝ) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (σ : Accuracy P) (η : ℝ) (U : Y.Anchors) (C D : Cutoff)
    (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.leadingValue m U Z C D x (F E) w h s

variable {m j : ℕ} [NeZero m]

theorem leading_estimate {U : Y.Anchors} {M : CircuitFamily N m j}
    (hv : ShieldedTerms Y r Z σ η U M)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (x : space N)
    (hb : Y.ExcessBounds m r Z σ η U C D x) :
    Rate (target m) (fun h s => Y.selectedTrace m r F Z σ η U C D x h s - Y.leadingTrace m r F Z σ η U C D x h s) := by
  let f E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.selectedValue m U Z C D x (F E) w h s
  let g E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E), Y.leadingValue m U Z C D x (F E) w h s
  refine signed_rate f g fun E => ?_
  have he (w : Y.SlotWord (F E)) (hw : w ∈ Y.tipSlots r Z σ η (F E)) :
      Rate (target m) (fun h s => Y.selectedValue m U Z C D x (F E) w h s -
        Y.leadingValue m U Z C D x (F E) w h s) := by
    exact excess_rate hv hw hz hc hd x hb
  simpa only [f,g,Finset.sum_sub_distrib] using Rate.sum _ _ he

end Mesh
end Polygon.Transfer.NormalForm.Sectors
