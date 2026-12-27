import Polygon.OrbitCoincideModelCenter
import Polygon.OrbitUnfoldOrigin

/-! # Recover the full arm model without changing the measured coefficient -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 950000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff


namespace Scan

open CutOrder Shear.Axis

def Models (U : Scan hn hR B) : Prop :=
  ∀ {E : Finset (Fin (U.Q.n+1))} {w : U.grid.Y.SlotWord (U.grid.clock E)}
      (hw : included U.grid E w) (hp : (U.full.spot E w hw).Fixed r)
      {u} (I : U.Labels hw u),
    let c := I.atWord (w:=w) rfl
    ∀ ho : c.order = r, ∃ i : Fin k,
      B.first i = B.first (index U.arms hp I) ∧ B.W i = B.W (index U.arms hp I) ∧
      ∃ (D : Circuit n r) (b : Fin r), (∀ v, (B.circuits i).legs v = D.legs (v+b)) ∧
        ∀ v, ExactArm (label ho v) (label ho (v+1)) (start ho v) (last ho v)
          (CornerPlan.length ho v) (c.join.arm ho v) (D.legs v)

lemma models_of_placement (U : Scan hn hR B)
    (h : ∀ {E : Finset (Fin (U.Q.n+1))} {w : U.grid.Y.SlotWord (U.grid.clock E)}
      (hw : included U.grid E w), (U.full.spot E w hw).Fixed r →
      ∀ {u} (I : U.Labels hw u), let c := I.atWord (w:=w) rfl
      ∀ ho : c.order = r, c.Placement B ho) : U.Models := by
  intro E w hw hp u I c ho
  obtain ⟨i,hl,hw',D,b,he,ha⟩ := h hw hp I ho
  have H := (U.arms _ _ _ hp _ I).choose_spec.choose_spec
  have hl' : B.length i = B.length (index U.arms hp I) := hl.trans H.1.symm
  exact ⟨i,by rw [CircuitFamily.first,CircuitFamily.first,hl'],hw'.trans H.2.symm,D,b,he,ha⟩

theorem models {h₅ : 5 ≤ n} {T : Shear.Selection n (canonical h₅).available (Fin r)}
    {O : Fin k → Shear.Order n r (Fin r)} (J : IsolatedWindow h₅ hR T O)
    (hr : 3 ≤ r) (hk : 0 < k) (hg : ∀ i, (O i).legal T.F)
    (U : Scan hn hR (Shear.Order.family O T h₅ hr hk hg)) : U.Models := by
  apply U.models_of_placement
  intro E w hw _ u I c ho
  exact c.selected_placement J hr hk hg rfl ho (U.full.spot E w hw).cl

open Hexagon Hexagon.Physical
theorem hex_models {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    (U : Scan hn hR (Hexagon.Physical.family (trials_pos j))) : U.Models := by
  apply U.models_of_placement
  intro E w hw _ u I c ho
  exact c.hex_placement (q:=j) (U.full.spot E w hw).cl ho

end Scan
end Polygon.Transfer.NormalForm.Sectors.Unfold
