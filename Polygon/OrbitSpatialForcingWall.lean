import Polygon.OrbitSpatialForcingQuadrature
import Polygon.OrbitSpatialForcingEven

/-! # Dirichlet spectral initialization from a single planar wave
The error is uniform in the angle of the lifted direction to the boundary. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
variable {C : Cutoff} {h : ℝ}

set_option maxHeartbeats 650000 in
theorem wall_filter (H : Arena z K) (J : Lift z K x ξ c p v)
    (hi : diskChart z K p R i) (hc : Away C) (h : ℝ)
    (hjet : ∀ s : ℝ, |s| ≤ T → TubeJet u a s (center x ξ s) r ε) (hr : r + T ≤ R) (ht : 0 ≤ T) :
    ‖massView K z c i (planarFilter hc h T u) -
      localCos K hc 0 h T (massView K z c i (u 0))‖ ≤ signalMass hc * (4*T^2*ε) := by
  have ha (s : ℝ) (hs : |s| ≤ T) :=
    (hjet s hs).anchor J hi (by linarith)
  have hb (t : ℝ) (ht : |t| ≤ T) :
      ‖massView K z c i (u t) + massView K z c i (u (-t)) -
        doubleCos K t (massView K z c i (u 0))‖ ≤ 4*T^2*ε := by
    simp only [massView_apply]
    have hx := disk_even H ha ht
    simp only [Function.comp_apply] at hx
    exact hx
  exact filter_gap (u := u) hc h (massView K z c i) (fun s hs => (hjet s hs).continuous) hb
    ((norm_nonneg _).trans (hb 0 ((abs_zero).le.trans ht)))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
