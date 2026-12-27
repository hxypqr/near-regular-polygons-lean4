import Polygon.OrbitEscapeClockFlux

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Change
open CutOrder
variable (A : Change Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m U)
    (W : Walls Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m)
    (I : Mesh.Seed P S (Y.A.edge ∘ w) X l)
    (K : Mesh.Seed P S (Y.A.edge ∘ w) X (A.label l))

include A I K in
lemma step_eq (j) (hj : j ∉ I.G.cuts) (z : space n) (y : Plane) :
    Path.iso z (developments (Y.A.edge ∘ w) K.G.image j) (Seam.move z m U j y) =
    Seam.move z m U (previous j) (Path.iso z (developments (Y.A.edge ∘ w) I.G.image j) y) := by
  apply dist_eq_zero.mp
  exact (A.trail_eq j (Finset.notMem_compl.mp hj) _ (I.G.direct j hj) z _ y).trans (dist_self _)

include A I K in
lemma route_eq (i) (hi : i ∈ I.G.cuts) (d : ℕ)
    (hd : ∀ j < d, i+(j:Fin (S.degree+1))+1 ∉ I.G.cuts)
    (z : space n) (y : Plane) :
    Path.iso z (K.joined.route i d) (Seam.move z m U (i+↑d) y) =
    Path.iso z (I.joined.route i d) y := by
  induction d generalizing y with
  | zero =>
    rw [Nat.cast_zero,add_zero,(A.unchanged i (Finset.mem_compl.mp hi) z y).2]
    rfl
  | succ d ih =>
    have he := A.step_eq I K _ (hd d (by omega)) z y
    rw [previous_sub,add_sub_cancel_right] at he
    rw [Nat.cast_succ,←add_assoc,Join.route,Join.route]
    simp only [Path.iso_append,show K.joined.word = fun _ => [] from rfl,
      show I.joined.word = fun _ => [] from rfl,List.reverse_nil,show Path.iso z [] = 1 from rfl,mul_one]
    change Path.iso z (K.joined.route i d) (Path.iso z (developments (Y.A.edge ∘ w) K.G.image _)
      (Seam.move z m U _ y)) =
      Path.iso z (I.joined.route i d) (Path.iso z (developments (Y.A.edge ∘ w) I.G.image _) y)
    rw [he]
    exact ih (fun j hj => hd j (by omega)) _

variable {r : ℕ} [NeZero r]

include A I K in
theorem arm_eq (ho : I.G.cuts.card = r) (i : Fin r) (z : space n) :
    Path.iso z (K.joined.arm ho i) = Path.iso z (I.joined.arm ho i) := by
  ext y : 1
  have he := A.route_eq I K _ (marked ho i) _ (no_intermediate ho i) z y
  rw [eq_sub_of_add_eq (CutOrder.arrival ho i),←previous_sub,
    (A.unchanged _ (Finset.mem_compl.mp (marked ho (i+1))) z y).1] at he
  simpa only [Join.arm,show K.joined.word = fun _ => [] from rfl,
    show I.joined.word = fun _ => [] from rfl,List.reverse_nil,List.append_nil] using! he

include A I K in
theorem length_eq (ho : I.G.cuts.card = r) :
    ArmRecord.phaseLength (CornerPlan.label (C:=K.G) ho) (K.joined.arm ho) =
      ArmRecord.phaseLength (CornerPlan.label (C:=I.G) ho) (I.joined.arm ho) := by
  funext z
  unfold ArmRecord.phaseLength
  apply Finset.sum_congr rfl
  intro i _
  rw [A.arm_eq I K ho]
  rfl

end Change

end Polygon.Transfer.NormalForm.Sectors.Unfold
