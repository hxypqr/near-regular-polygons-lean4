import Polygon.OrbitUnfoldPool

/-! # The remaining reference identities only involve the fixed words -/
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

def Registered (A : PhysicalSamples B U.Q U.radius U.grid.clock) : Prop :=
  Fitted A ∧ ∀ E w i, A.Passage U.grid.Y E w i →
    ¬U.grid.Y.Overfull U.grid.Z (U.grid.clock E) w r

theorem physical {A : PhysicalSamples B U.Q U.radius U.grid.clock} (h : U.Registered A)
    {a : ℝ} (hp : U.Local A.ordered (A.origins U.grid.Y) a) :
    B.ScaledApproximation U.grid.C hn hR a := by
  apply U.scaled
  apply U.balance _ _ hp
  intro E w i hne
  exact U.full.physical U.small h.1 h.2
    (i:=i) (by_contra fun h₀ => hne (A.no_passage U.grid.F h₀))

open Hexagon Hexagon.Physical
variable {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    (V : Scan hn hR (Hexagon.Physical.family (trials_pos j)))

theorem six {A : HexSamples V.Q V.radius V.grid.clock} (hf : A.FineClock) (hc : HexFitted A)
    (hp : V.Local A.ordered (A.origins V.grid.Y V.step) 1) :
    (Hexagon.Physical.family (trials_pos j)).Approximation V.grid.C hn hR := by
  apply V.approximation
  apply V.balance _ _ hp
  intro E w i hne
  exact V.full.hex V.small hc hf (i:=i)
    (by_contra fun h₀ => hne (A.mobileMass_zero_of_no_passage V.grid.F h₀))

end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
