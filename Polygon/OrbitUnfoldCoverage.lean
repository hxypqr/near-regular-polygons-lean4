import Polygon.OrbitUnfoldCounted
import Polygon.OrbitDensityMark

/-! # The only time-origin tests needed at the reference shape -/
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
    {A : PhysicalSamples B U.Q U.radius U.grid.clock} {N : ℕ}

theorem from_cover (ha : U.Registered A) (hn' : 0 < N)
    (hc : U.Covers A.ordered (A.origins U.grid.Y) N) :
    U.Local A.ordered (A.origins U.grid.Y) (N:ℝ)⁻¹ := by
  apply U.local_of_cover _ _ hn' hc
  intro E _ w hw hp he i
  apply A.no_passage
  rintro ⟨hE,t,ht,hu⟩
  obtain ⟨l,I,_⟩ := U.stable.observation (NeZero.pos r) hp U.grid.confined U.small U.grid.scale
    hu (ha.1 E hE i t ht (fun j => (hu j).2.1))
  exact he ⟨l,I⟩

open Hexagon Hexagon.Physical
variable {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    (V : Scan hn hR (Hexagon.Physical.family (trials_pos j)))
    {A : HexSamples V.Q V.radius V.grid.clock}

theorem hex_cover (ha : HexFitted A)
    (hc : V.Covers A.ordered (A.origins V.grid.Y V.step) 1) :
    V.Local A.ordered (A.origins V.grid.Y V.step) 1 := by
  have h := V.local_of_cover _ _ (by decide : 0 < 1) hc
  simp only [Nat.cast_one,inv_one] at h
  apply h
  intro E _ w hw hp he i
  apply A.mobileMass_zero_of_no_passage
  rintro ⟨hE,t,ht,hu⟩
  obtain ⟨l,I,_⟩ := V.stable.observation (by decide : 0 < 3) hp V.grid.confined V.small V.grid.scale
    hu (ha E hE i t ht (fun j => (hu j).2.1))
  exact he ⟨l,I⟩

end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
