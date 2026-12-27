import Polygon.OrbitSpatialAssigned
import Polygon.OrbitRouteMatched
import Polygon.OrbitRouteExcess

/-! # Count strict visits and read the physical flux on every retained stationary term -/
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

open Shear.Billiard CutOrder Cone.Slab CornerRate

namespace CornerPlan
variable {k : ℕ} {e : Fin (k+1) → Fin N} {T : Fin (k+1) → ℝ}
    {X : Fin (k+1) → Plane} {G : CornerPlan e T X}

def Leading (G : CornerPlan e T X) (R : Body) (M : CircuitFamily N m j) :=
  (∀ i ∈ G.cuts, X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts ∧
    ∀ b, Legal (readings (e i) (X (previous i)) (X i) 0 b).1) ∧
    ∃ (hc : G.cuts.card = m) (w : Fin m → List (Fin N)) (a : Fin j),
      (∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) ((M.circuits a).legs i)) ∧
      M.length a = ArmRecord.phaseLength (label hc) w ∧
      M.first a = ArmRecord.first (label hc) w ∧ M.W a = flux hc w ∧
      ∀ i, StrictFront (e (atSlot hc i)) (X (previous (atSlot hc i))) (X (atSlot hc i))
        (alpha (M.circuits a).legs i) (betaRay (M.circuits a).legs i)

def ResolvedPlan (G : CornerPlan e T X) (R : Body) (M : CircuitFamily N m j) :=
  G.RadialChange ∨ (¬G.Varies R ∧ (∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts) ∧
    (m < G.strictCuts.card ∨ G.Leading R M))

theorem resolve_plan (I : IsolatedWindow h₅ hR B O)
    (hm : 3 ≤ m) (ht : ∀ i, T i ∈ Ioo (0:ℝ) (3/4))
    (hs : ∑ i, T i = ∑ i, B.length i) {M : CircuitFamily N m j}
    (hl : G.Located R) (h : G.Classified R M)
    (hv : ¬G.Varies R → ∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts) :
    G.ResolvedPlan R M := by
  rcases h with hr|⟨hn,hc⟩
  · exact .inl hr
  refine .inr ⟨hn,hv hn,?_⟩
  rcases hc with he|he
  · exact .inl ((strict_count I hm (fun i => (ht i).1) hs hl hn).2 he)
  exact .inr ⟨fun i hi => he.open_visit h₅ hR hl hi (ht i).2,he.physical h₅ hR hl⟩

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

