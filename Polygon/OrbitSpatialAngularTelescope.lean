import Polygon.OrbitSpatialAngularReplacement

/-! # Trace cost of replacing every angular factor -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

variable {X Y : Fin (m+4) → Op} {ε : ℝ}

theorem telescope (b : HilbertBasis ι ℂ Ambient) (hr : 0 ≤ R) (hm : 0 ≤ M)
    (hx : ControlledWord R M X) (hy : ControlledWord R M Y) (he : LocalError X Y ε) :
    ‖total b X - total b Y‖ ≤ ((m:ℝ)+4) * (ε * cost m R M) := by
  have h (s : Finset (Fin (m+4))) :
      ‖total b X - total b (splice X Y s)‖ ≤ (s.card:ℝ) * (ε * cost m R M) := by
    induction s using Finset.induction_on with
    | empty => simp [show splice X Y ∅ = X from by ext1; simp [splice]]
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (total b (splice X Y s)) _).trans
        (add_le_add ih (replacement b hr hm hx hy he s hi))
  simpa [show splice X Y Finset.univ = Y from by ext1; simp [splice]] using h Finset.univ

end Polygon.Transfer.NormalForm.Sectors.Angular

