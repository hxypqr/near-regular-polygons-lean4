import Polygon.OrbitStageMoving
import Polygon.OrbitStageHex

/-! # Uniform time scales for position and velocity -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

section
variable [NeZero m] {B : CircuitFamily n m k} {Q : Subdivision hn hR B.L}
    {T : Finset (Fin (Q.n+1)) → Window.Schedule (Q.n+1)}

def Tracked (A : PhysicalSamples B Q ℓ T) :=
  ∀ i, LocalPath n R B.L (Q.t+Q.t) (A.route i)

lemma Tracked.fitted {A : PhysicalSamples B Q ℓ T} (h : Tracked A) : Fitted A :=
  fit h
end

theorem tracking [NeZero m] (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    (B : CircuitFamily n m k) :
    ∃ d : ℝ, 0 < d ∧ ∀ P : Subdivision hn hR B.L, P.t+P.t < d →
      ∀ {ℓ T} (A : PhysicalSamples B P ℓ T), Tracked A := by
  have hu := eventually_all.mpr fun i => small_circuit h₅ hR (B.circuits i) B.L
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff_ball.mp hu
  refine ⟨d,hd,fun P hp {ℓ T} A => fun i => ?_⟩
  refine hh _ ?_ i A.gap _ (A.physical i)
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (add_pos P.pos P.pos)]
  exact hp

open Hexagon Hexagon.Physical
section
variable {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {Q : Subdivision hn hR (baseLength (trials j))}
    {T : Finset (Fin (Q.n+1)) → Window.Schedule (Q.n+1)}

def HexTracked (A : HexSamples Q ℓ T) :=
  ∀ i, LocalPath 6 R (baseLength (trials j)) (Q.t+Q.t) (A.route i)

lemma HexTracked.fitted {A : HexSamples Q ℓ T} (h : HexTracked A) : HexFitted A :=
  fit_hex h
end

theorem tracking_hex (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12) :
    ∃ d : ℝ, 0 < d ∧ ∀ P : Subdivision hn hR (baseLength (trials j)), P.t+P.t < d →
      ∀ {ℓ T} (A : HexSamples P ℓ T), HexTracked A := by
  obtain ⟨g,hg⟩ := HexCurve.family_curves hR j
  have hu := eventually_all.mpr fun i => hex_loop hR (hg i)
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff_ball.mp hu
  refine ⟨d,hd,fun P hp {ℓ T} A => fun i => ?_⟩
  rw [← (hg i).unique (A.physical i)]
  refine hh _ ?_ i
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (add_pos P.pos P.pos)]
  exact hp

end Stage
end Polygon.Transfer.NormalForm.Sectors
