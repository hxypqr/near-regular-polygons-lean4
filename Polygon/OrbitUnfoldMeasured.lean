import Polygon.HeatSpectrumTimes

/-! # The measured trace, before identifying the total mass of each cycle

Both experiments construct their own cutoffs. The error estimate is uniform
in the radial parameter and does not assume any registration condition.
-/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Core Shear.Core.Arms Shear.Axis Shear.Order OrbitMark.Closing
open Mesh CornerPlan Stage CornerCutoff
open scoped Classical

variable {n : ℕ} [NeZero n] {R : Body}

theorem general_measured (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    {d : ℕ} (T : Shear.Core.Layout n (4*(d*n)+3))
    (S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)))
    (hf : S.F = labels h₅ h₆ hR (physicalWords_spec h₅) T)
    {k : ℕ} (O : Fin k → Shear.Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
    (hg : ∀ i, (O i).legal S.F) (hc : Shear.Core.Complete S.F O) :
    let B := Shear.Order.family O S h₅ (by omega) hk hg
    let r := 4*(d*n)+3
    ∃ U : Scan hn hR B, ∀ x : space n,
      Rate ((r:ℝ)/2-3/4) (fun h s => B.unscaled U.grid.C hn hR h (s • x) -
        h^((r:ℝ)/2-1) • evaluate (tone B U.grid.C (s • x)) U.realWeights) := by
  obtain ⟨I⟩ := isolated_window h₅ h₆ hR (physicalWords_spec h₅) T S hf O (by omega) hc
  obtain ⟨U,_⟩ := Scan.general (hn:=hn) I (by omega) hk hg
  exact ⟨U,U.measured⟩

open Hexagon Hexagon.Physical
theorem hexagon_measured (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12) :
    let B := Hexagon.Physical.family (trials_pos j)
    ∃ U : Scan hn hR B, ∀ x : space 6,
      Rate ((3:ℝ)/2-3/4) (fun h s => B.unscaled U.grid.C hn hR h (s • x) -
        h^((3:ℝ)/2-1) • evaluate (tone B U.grid.C (s • x)) U.realWeights) := by
  obtain ⟨U,_⟩ := Scan.hex (hn:=hn) (hR:=hR) j
  exact ⟨U,U.measured⟩

end Polygon.Transfer.NormalForm.Sectors.Unfold
