import Polygon.HeatSpectrumCore
import Polygon.OrbitAxisPartitionClock

/-! # Closing the actual time origins across the clock seam -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Set OrbitMark OrbitFactor Tail.Fan Hexagon Hexagon.Physical
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {R : Body} {n m k : ℕ} [NeZero n] [NeZero m] {hn : 3 ≤ n}
    {hR : Regular n R} {L ℓ : ℝ} {B : CircuitFamily n m k}

theorem clock_glue (P : Subdivision hn hR L) {f : ℝ → Plane} (he : f L = f 0)
    (i : Fin (P.n+1)) :
    HexCurve.glue f f L (L + (i.val:ℝ)*P.t) =
    HexCurve.glue f f L (0 + (i.val:ℝ)*P.t) := by
  have h := mul_le_mul_of_nonneg_right
    (show (i.val:ℝ) ≤ P.n by exact_mod_cast Nat.le_of_lt_succ i.isLt) P.pos.le
  have ht : 0 ≤ (i.val:ℝ)*P.t := mul_nonneg (Nat.cast_nonneg _) P.pos.le
  rw [HexCurve.glue_right he (by linarith : L ≤ L+(i.val:ℝ)*P.t),
    add_sub_cancel_left,zero_add,HexCurve.glue,if_pos (by linarith [P.duration,P.pos] : (i.val:ℝ)*P.t ≤ L)]

theorem PhysicalSamples.closed_clock {P : Subdivision hn hR B.L}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    (A : PhysicalSamples B P ℓ T) (Y : Mesh P) (a : Fin k) :
    (A.origins Y).X a B.L = (A.origins Y).X a 0 := by
  have h := (A.physical a).chain
  exact funext (clock_glue P (h.finish.trans h.start.symm))

theorem HexSamples.closed_clock {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    (A : HexSamples P ℓ T) (Y : Mesh P) (ht : P.t < 1) (a : Fin 48) :
    (A.origins Y ht).X a (baseLength (trials j)) = (A.origins Y ht).X a 0 := by
  have h := (A.physical a).chain
  exact funext (clock_glue P (h.finish.trans h.start.symm))

end Polygon.Transfer.NormalForm.Sectors
