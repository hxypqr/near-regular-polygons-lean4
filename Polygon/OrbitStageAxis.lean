import Polygon.OrbitStageRegister
import Polygon.OrbitUnfoldScan

/-! # Physical support on one axis for each retained word -/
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
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff



namespace Scan
variable (U : Scan hn hR B)
    {A : PhysicalSamples B U.Q U.radius U.grid.clock}
    {E : Finset (Fin (U.Q.n+1))} {w : U.grid.Y.SlotWord (U.grid.clock E)}
    {hw : included U.grid E w}
    {l₁ : Fin ((U.grid.clock E).degree+1) → Beam.Image}

theorem physical_axis (hA : Fitted A) (hE : Isolated E)
    (hf : (U.full.spot E w hw).Fixed r)
    (I : Mesh.Seed U.Q (U.grid.clock E) (U.grid.Y.A.edge ∘ w) (U.full.spot E w hw).center l₁)
    (i : Fin k) :
    ∀ᵐ t ∂volume.restrict (Icc 0 B.L),
      U.grid.F.registered A.ordered U.radius 0 E w ((A.origins U.grid.Y).X i t) ≠ 0 →
      ∃! s : ℝ, |s| ≤ (U.full.spot E w hw).d ∧
        A.sites hE i t = Clock.sites (U.full.spot E w hw) (U.full.side E w hw) I s := by
  filter_upwards [(A.physical i).open_samples U.Q] with t ht hg
  have ho (j) : A.sites hE i t j ∈ interior R.pts := ht.2 _
  simp only [Mobile.registered,dif_pos hE] at hg
  exact Clock.from_gate U.stable (NeZero.pos r) hf (U.full.check E w hw) U.grid.F I
    U.grid.confined U.small U.grid.scale ho (hA E hE i t ht.1 ho) hg

section
open Hexagon Hexagon.Physical
variable {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    (V : Scan hn hR (Hexagon.Physical.family (trials_pos j)))
    {A : HexSamples V.Q V.radius V.grid.clock}
    {E : Finset (Fin (V.Q.n+1))} {w : V.grid.Y.SlotWord (V.grid.clock E)}
    {hw : included V.grid E w}
    {l₁ : Fin ((V.grid.clock E).degree+1) → Beam.Image}

theorem hex_axis (hA : HexFitted A) (hE : Isolated E)
    (hf : (V.full.spot E w hw).Fixed 3)
    (I : Mesh.Seed V.Q (V.grid.clock E) (V.grid.Y.A.edge ∘ w) (V.full.spot E w hw).center l₁)
    (i : Fin 48) :
    ∀ᵐ t ∂volume.restrict (Icc 0 (baseLength (trials j))),
      V.grid.F.registered A.ordered V.radius 0 E w ((A.origins V.grid.Y V.step).X i t) ≠ 0 →
      ∃! s : ℝ, |s| ≤ (V.full.spot E w hw).d ∧
        A.sites hE i t = Clock.sites (V.full.spot E w hw) (V.full.side E w hw) I s := by
  filter_upwards [(A.physical i).open_samples V.Q] with t ht hg
  have ho (u) : A.sites hE i t u ∈ interior R.pts := ht.2 _
  simp only [Mobile.registered,dif_pos hE] at hg
  exact Clock.from_gate V.stable (by decide : 0 < 3) hf (V.full.check E w hw) V.grid.F I
    V.grid.confined V.small V.grid.scale ho (hA E hE i t ht.1 ho) hg

end
end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
