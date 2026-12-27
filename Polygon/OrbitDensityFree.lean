import Polygon.OrbitDensityFlat

/-! # Smooth interpolation independent of the spatial gate -/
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


def freeInterpolation (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (J : Finset (Fin (S.degree+1))) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image) (C D : Cutoff) (k : ℕ)
    (q : Mobile.AmbientPhase N S.degree) :=
  slotFrequency S C D q.2.2.2 * Y.extendedProduct Z S w J V l k q.2.1 q.1 q.2.2

variable {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

lemma split_interpolation (F : Mobile Y Z) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image) (C D : Cutoff) (k : ℕ)
    (q : Mobile.AmbientPhase N S.degree) :
    F.interpolation S w J V l C D k q =
      (F.G.layout q.2.1).spatialWeight w q.2.2.1 * Y.freeInterpolation S w J V l C D k q :=
  mul_assoc _ _ _

theorem free_open (V : Y.SeriesBundle Z S w J) (hc : Away C) (hd : Away D)
    (h : ℝ) {v : CycleSpace S.degree} (hp : ∀ i, 0 < v.2 i)
    (hx : ∀ i, Y.ClosedSite Z S w J V l 0 i (v.1 (previous i)) (v.1 i))
    (ho : ∀ i hi, (V i hi).OpenTable) :
    ∀ᶠ u in 𝓝 (h,(0:space N),v), ∀ k,
      ContDiffAt ℝ ∞ (Y.freeInterpolation S w J V l C D k) u := by
  filter_upwards [Y.extendedProduct_open Z S w J V l h hp hx ho] with u hu k
  refine ContDiffAt.mul ?_ (hu k)
  unfold slotFrequency
  apply contDiffAt_prod
  intro i _
  exact ((Complex.ofRealCLM.contDiff.comp
    (smooth_chi (TimeSlot.bandpass_away hc hd (S.label i)))).comp
      (f:=fun q : ℝ × space N × CycleSpace S.degree => q.2.2.2 i) (by fun_prop)).contDiffAt

namespace Center
variable (c : Y.Center)
abbrev axisSite (v : ℝ × ℝ) := c.F (Longitudinal.axis c.S.degree v)
def Touch (y : Fin (c.S.degree+1) → Plane) : Prop :=
  ∀ i ∈ c.A.cuts, y (previous i) ∈ Y.A.supports (c.w (previous i)) ∧
    y i ∈ Y.A.supports (c.w i)

lemma zero_axis (h : c.Flat) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (V : Y.SeriesBundle Z c.S c.w c.J) (C D : Cutoff) (k : ℕ)
    {v : ℝ × ℝ} (hu : c.A.Spaced (fun _ => v.1))
    (hs : c.Room (c.axisSite v)) (hw : c.Touch (c.axisSite v).1) :
    Y.freeInterpolation c.S c.w c.J V c.l C D k (0,0,c.axisSite v) =
      slotFrequency c.S C D (c.axisSite v).2 * c.join.product (c.axisSite v) := by
  unfold freeInterpolation
  by_cases hf : slotFrequency c.S C D (c.axisSite v).2 = 0
  · simp [hf]
  have hp := c.slot_pos (v:=c.axisSite v) hf
  have hu' (i) : Y.FactorSite Z c.S c.w c.J V c.l 0 i
      ((c.axisSite v).1 (previous i)) ((c.axisSite v).1 i) := by
    by_cases hi : i ∈ c.J
    · rw [FactorSite,dif_pos hi]
      exact c.direct_bound h hu hi
    rw [FactorSite,dif_neg hi]
    have ht : i ∈ c.A.cuts := by simpa only [Center.J,Finset.mem_compl,not_not] using hi
    have hG := (normal_data hn hR).self_of_nhds
    rw [Shear.regular_zero hn hR] at hG
    exact ⟨⟨Metric.mem_closedBall_self (V i hi).pos.le,hw i ht⟩,
      siteScene_inside hG (hs i ht).1 (hs i ht).2⟩
  rw [Y.extendedProduct_zero _ _ _ _ V c.l k hp hu',← c.flat_leading h]
  exact congrArg (_ * ·) (c.leading_axis hz hu)

end Center
end Mesh
end Polygon.Transfer.NormalForm.Sectors
