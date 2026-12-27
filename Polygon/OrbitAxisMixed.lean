import Polygon.OrbitAxisModels
import Polygon.OrbitMobileSymbols

/-! # Localized joined amplitudes with arbitrary spectral partitions

Each chart may use its own compactly supported function of position
and frequency. The normalized local density and the phase are taken
from the same circuit. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Longitudinal CutOrder CornerPlan MeasureTheory
open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


open scoped Fin.CommRing

namespace Mobile
variable {n r j : ℕ} [NeZero n] [NeZero r] (B : CircuitFamily n r j)
    (C : Cutoff) (x : space n) (s : ℝ)

def channelAt (i : Fin j) (p : ℝ) :=
  CircuitFamily.scalar r 1 * (B.W i • (C.band.weight p •
    phase (p * B.first i (s • x))))

lemma continuous_channelAt (i : Fin j) : Continuous (channelAt B C x s i) := by
  have h := C.band.continuous
  unfold channelAt Hexagon.Packet.phase
  fun_prop

lemma channelAt_integral (i : Fin j) (g : ℝ → ℝ) :
    (∫ v : ℝ × ℝ, g v.1 • channelAt B C x s i v.2) =
    (∫ t, g t) • (CircuitFamily.scalar r 1 * (B.W i •
      Hexagon.Packet.profile C (B.first i (s • x)))) := by
  rw [Measure.volume_eq_prod,integral_prod_smul g (channelAt B C x s i)]
  unfold channelAt Hexagon.Packet.profile
  rw [integral_const_mul,integral_smul]

end Mobile

namespace Mesh.Center
variable {n r j : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {C D : Cutoff}
    (c : Y.Center) (U : c.Box) {B : CircuitFamily n r j}

theorem lead_mixed (ho : c.order = r) (i : Fin j)
    (hm : B.length i = ArmRecord.phaseLength (label ho) (c.join.arm ho))
    (hw : B.W i = flux ho (c.join.arm ho))
    (x : space n) (s : ℝ) (a : c.Symbol) (m : ℝ × ℝ → ℝ)
    (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (hu : ∀ v, m v ≠ 0 → c.A.Spaced (fun _ => v.1))
    (ha : ∀ᵐ v : ℝ × ℝ, let w := c.F (Longitudinal.axis c.S.degree v)
      a (0,s) w = m v • (slotFrequency c.S (adjusted B hc) D w.2 * c.join.product w)) :
    c.lead U x a s = ∫ v, m v • Mobile.channelAt B C x s i v.2 := by
  rw [lead,←integral_const_mul,←integral_smul]
  apply integral_congr_ae
  filter_upwards [ha] with v hv
  rw [Mobile.channelAt,hw,CircuitFamily.first,hm]
  apply c.join.coefficient_at ho c.located hn U.signs C x s a v (m v) (hu v)
  change a (0,s) (c.F (Longitudinal.axis c.S.degree v)) = m v •
    (slotFrequency c.S (adjusted B hc) D (fun _ => v.2) *
      c.join.product (c.F (Longitudinal.axis c.S.degree v))) at hv
  rw [slotFrequency_diagonal _ hd,adjusted_chi] at hv
  exact hv

end Mesh.Center

end Polygon.Transfer.NormalForm.Sectors
