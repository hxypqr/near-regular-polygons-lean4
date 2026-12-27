import Polygon.OrbitDensityAmount

/-! # The reference channel of a single folded sheet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
open Metric Coherent.Moving
variable {e : Fin (S.degree+1) → Fin N} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image}

namespace Seed
open CutOrder Mobile
variable {r j : ℕ} [NeZero r] {B : CircuitFamily N r j}

lemma diagonal (S : Window.Schedule (P.n+1)) (hc : Away C) (hd : Surrounds D (adjusted B hc))
    {p : ℝ} (hp : C.band.weight p ≠ 0) :
    slotFrequency S (adjusted B hc) D (fun _ => p) ≠ 0 := by
  rw [slotFrequency_diagonal S hd, adjusted_chi]
  obtain ⟨δ,hδ,h⟩ := hc
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hp
    (Real.rpow_pos_of_pos (hδ.trans_le (h p hp)) _).ne')

variable (I : Seed P S e X l) (F : Mobile Y Z) (hw : Y.A.edge ∘ w = e)
    (m : Fin (S.degree+1) → Option (Fin N))

/-- Weighted spatial mask seen at the actual phase shift. -/
def clock (t : ℝ) : ℝ :=
  let c := I.atWord hw
  (c.wallGate F m (Unfold.weight m) 0 (c.A.arriveAt (fun _ => t))).re

lemma clock_eq (t : ℝ) :
    I.clock F hw m t = Unfold.weight m * (Unfold.gate F w m 0
      ((I.atWord hw).A.arriveAt (fun _ => t))).re := by
  simp only [clock,Center.wallGate,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rfl

variable {I F hw m}
    {V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)}

lemma mask_clock {hc : Away C} (hd : Surrounds D (adjusted B hc))
    {b : (I.atWord hw).Field → ℝ}
    (H : (I.atWord hw).Full (adjusted B hc) D
      ((I.atWord hw).wallGate F m (Unfold.weight m)) b)
    (v : ℝ × ℝ) (hv : C.band.weight v.2 ≠ 0) :
    (I.atWord hw).sectionMask ((I.atWord hw).wallGate F m (Unfold.weight m)) b v =
      I.clock F hw m v.1 := by
  let c := I.atWord hw
  let g := c.wallGate F m (Unfold.weight m)
  have hy : (c.axisSite v).1 = c.A.arriveAt (fun _ => v.1) :=
    congrArg Prod.fst (c.axis_eval v)
  change b (0,0,c.axisSite v) * (g 0 (c.axisSite v).1).re =
    (g 0 (c.A.arriveAt (fun _ => v.1))).re
  rw [← hy]
  by_cases hg : g 0 (c.axisSite v).1 = 0
  · simp [hg]
  rw [H _ hg (diagonal c.S hc hd hv),one_mul]

set_option maxHeartbeats 1600000 in
theorem Certified.profile {hc : Away C} (hd : Surrounds D (adjusted B hc))
    (A : I.Certified F hw m (Unfold.weight m) V (adjusted B hc) D)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (x : space N) (s : ℝ)
    (ho : (I.atWord hw).order = r) (i : Fin j)
    (hl : B.length i = ArmRecord.phaseLength (label ho) ((I.atWord hw).join.arm ho))
    (hf : B.W i = flux ho ((I.atWord hw).join.arm ho)) :
    I.amount F hw m (adjusted B hc) D x s =
      (∫ t, I.clock F hw m t) • (CircuitFamily.scalar r 1 *
        (B.W i • Hexagon.Packet.profile C (B.first i (s • x)))) := by
  obtain ⟨W,b,hA,_,H,_⟩ := A
  have he := (I.atWord hw).lead_mixed ((I.atWord hw).boxFor x)
    ho i hl hf x s _ _ hc hd (hA x).spacing_of_mask
      (Eventually.of_forall ((hA x).readout (I.flat hw) hz x 0 s))
  rw [← amount_eq hz x (hA x) H 0 s,he,← channelAt_integral B C x s i]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : C.band.weight v.2 = 0
  · simp [channelAt,hv]
  rw [mask_clock hd H v hv]

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
