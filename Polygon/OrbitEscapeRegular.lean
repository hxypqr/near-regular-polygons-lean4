import Polygon.OrbitEscapePhysical
import Polygon.OrbitUnfoldAmounts

/-! # Rapid decay for unresolved directions of full-plane phases -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Metric
open scoped Classical ContDiff

namespace Unfold
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

set_option maxHeartbeats 850000 in
theorem rapid_of_symbol
    (hl : l ∈ sheets e (elapsed P S) X)
    (hL : (CornerPlan.plan _ _ _ hl).Located R)
    (hm : ∃ i, (CornerPlan.plan _ _ _ hl).entering i ≠ (CornerPlan.plan _ _ _ hl).leaving i) :
    let J := directSet e (elapsed P S) X
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
      e = Y.A.edge ∘ w → ∀ m : Fin (S.degree+1) → Option (Fin n),
      ∀ V : Y.SeriesBundle Z S w J, ∀ C D : Cutoff, ∀ (x : space n) (k : ℕ),
      (∃ a : ℝ × ℝ → CycleSpace S.degree → ℂ,
        (∀ U, FastPatch.symbol U (closedBall (X,(1:Samples S.degree)) (3*d)) a) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ v, a (h,s) v =
          (weight m:ℂ)*gate F w m (h • s • x) v.1 *
            Y.freeInterpolation S w J V l C D k (h,h • s • x,v)) →
      ∀ q : ℝ, Rate q (mass F S w X J m V l C D x k) := by
  intro J
  filter_upwards [hL.full_regular hn hm] with d hd Y Z F w he m V C D x k ha q
  subst e
  obtain ⟨a,hs,he⟩ := ha
  obtain ⟨δ,hδ,D₀,hφ⟩ := hd x
  have heq : (CornerPlan.plan _ _ _ hl).cutsᶜ = J := compl_compl _
  have hphase : (CornerPlan.plan _ _ _ hl).fullPhase = Y.slotPhase S w X J l := by
    funext z v
    rw [CornerPlan.fullPhase,heq]
    rfl
  rw [hphase] at hφ
  letI : Measure.IsAddHaarMeasure (volume : Measure (CycleSpace S.degree)) := by
    let μ : Measure (Fin (S.degree+1) → Plane) := volume
    let ν : Measure (Fin (S.degree+1) → ℝ) := volume
    change Measure.IsAddHaarMeasure (μ.prod ν)
    letI : Measure.IsAddHaarMeasure μ :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin (S.degree+1) => (volume : Measure Plane))
    letI : Measure.IsAddHaarMeasure ν := isAddHaarMeasure_volume_pi _
    exact Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨B,hB⟩ := FastPatch.physical_rapid hδ (isCompact_closedBall _ _) hφ
    (hs _) S.degree J.card q
  refine ⟨B,?_⟩
  filter_upwards [he,hB] with h hh hu s hv
  have ht := hu s hv
  rw [funext (hh s hv)] at ht
  exact ht

end Unfold
end Polygon.Transfer.NormalForm.Sectors
