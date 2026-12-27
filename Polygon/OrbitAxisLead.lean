import Polygon.OrbitAxisEvaluate
import Polygon.OrbitHexWaveSommerfeldSlotDiagonal
import Polygon.OrbitWordParamSchedule

/-! # Normalized reference integral on the whole joined disk

Evaluation of the individual planar and radial principal factors
commutes with the unfolding. The spectral product collapses to the
original cutoff. Only the integral of the spatial weight remains. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh.Center
open Real Filter Topology Longitudinal CutOrder CornerPlan MeasureTheory
open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


open scoped Fin.CommRing
variable {n r j : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {C D : Cutoff}
    (c : Y.Center) (U : c.Box)

def signedProduct (C D : Cutoff) (m : CycleSpace c.S.degree → ℝ) : c.Symbol :=
  fun _ w => m w • (slotFrequency c.S C D w.2 * c.join.product w)

def alongRay (m : (Fin (c.S.degree+1) → Plane) → ℝ) (t : ℝ) :=
  m (c.A.arriveAt (fun _ => t))

variable (ho : c.order = r)

theorem lead_of_slots (x : space n) (s : ℝ) (a : c.Symbol) (m : ℝ → ℝ)
    (B : CircuitFamily n r j) (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (hu : ∀ t, m t ≠ 0 → c.A.Spaced (fun _ => t))
    (ha : ∀ᵐ v : ℝ × ℝ, let w := c.F (Longitudinal.axis c.S.degree v)
      a (0,s) w = m v.1 • (slotFrequency c.S (adjusted B hc) D w.2 * c.join.product w)) :
    c.lead U x a s =
      (∫ t, m t) • (CircuitFamily.scalar r 1 * (flux ho (c.join.arm ho) •
        profile C (ArmRecord.first (label ho) (c.join.arm ho) (s • x)))) := by
  let v := ArmRecord.first (label ho) (c.join.arm ho) (s • x)
  let W := flux ho (c.join.arm ho)
  let g := fun p => CircuitFamily.scalar r 1 * (W • (C.band.weight p • phase (p * v)))
  have he : (∫ p, g p) = CircuitFamily.scalar r 1 * (W • profile C v) := by
    unfold g Hexagon.Packet.profile
    rw [integral_const_mul,integral_smul]
  rw [lead,←integral_const_mul,←integral_smul]
  refine Eq.trans (b:=∫ y : ℝ × ℝ, m y.1 • g y.2) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [ha] with y hy
    apply c.join.coefficient_at ho c.located hn U.signs C x s a y (m y.1) (hu y.1)
    change a (0,s) (c.F (Longitudinal.axis c.S.degree y)) = m y.1 •
      (slotFrequency c.S (adjusted B hc) D (fun _ => y.2) *
        c.join.product (c.F (Longitudinal.axis c.S.degree y))) at hy
    rw [slotFrequency_diagonal _ hd,adjusted_chi] at hy
    exact hy
  rw [Measure.volume_eq_prod,integral_prod_smul m g,he]

theorem lead_signed (x : space n) (s : ℝ)
    (m : (Fin (c.S.degree+1) → Plane) → ℝ)
    (B : CircuitFamily n r j) (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (hu : ∀ t, c.alongRay m t ≠ 0 → c.A.Spaced (fun _ => t)) :
    c.lead U x (c.signedProduct (adjusted B hc) D (fun w => m w.1)) s =
      (∫ t, c.alongRay m t) • (CircuitFamily.scalar r 1 * (flux ho (c.join.arm ho) •
        profile C (ArmRecord.first (label ho) (c.join.arm ho) (s • x)))) := by
  refine c.lead_of_slots U ho x s _ _ B hc hd hu ?_
  filter_upwards with v
  simp only [signedProduct,alongRay,F,Longitudinal.axis,frame_apply,Pi.zero_apply,
    zero_smul,add_zero]
  rfl

end Polygon.Transfer.NormalForm.Sectors.Mesh.Center
