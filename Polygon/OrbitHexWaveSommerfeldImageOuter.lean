import Polygon.OrbitHexWaveSommerfeldImageSlice
import Polygon.OrbitHexWaveSommerfeldSlotBalls

/-! Support of the variables left outside the two-leg integral. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {C D : Cutoff} {r : ℝ}

namespace Mesh
variable (Y : Mesh P) {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {K : Body} {G : Pulse S} {h : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}

theorem image_support (ho : Y.imageOuter C D K h S w i G X Q ≠ 0) :
    (∀ j, j ≠ i → splice i X 0 j ∈ interior K.pts ∧
      splice i X 0 j ∈ Y.A.supports (w j)) ∧
    ∀ j, ((S.label j).bandpass C D).band.weight (Q j) ≠ 0 := by
  unfold imageOuter at ho
  have hu := left_ne_zero_of_mul (left_ne_zero_of_mul ho)
  have hm := left_ne_zero_of_mul hu
  have hf := right_ne_zero_of_mul hu
  constructor
  · have hx : X ∈ {U : Fin S.degree → Plane | ∀ j, j ≠ i → splice i U 0 j ∈ interior K.pts} := by
      by_contra hn
      exact hm (indicator_of_notMem hn _)
    rw [outerMasks,indicator_of_mem hx] at hm
    intro j hj
    refine ⟨hx j hj,subset_tsupport _ ?_⟩
    intro he
    exact hm (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩) he)
  intro j he
  apply hf
  unfold slotFrequency
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Cutoff.chi,he,zero_mul,Complex.ofReal_zero])

lemma image_splice (ho : Y.imageOuter C D K h S w i G X Q ≠ 0)
    {y : Plane} (hy : y ∈ Y.A.supports (w i)) :
    ∀ j, splice i X y j ∈ Y.A.supports (w j) := by
  intro j
  by_cases hj : j = i
  · rwa [hj,splice_same]
  rw [splice_other hj]
  exact ((Y.image_support ho).1 j hj).2

theorem image_enclosed (ho : Y.imageOuter C D K h S w i G X Q ≠ 0)
    {V : Y.SlotRegions} (H : Y.Encloses r Z V) (hw : w ∈ Y.surviving r Z S) :
    (∀ y ∈ Y.A.supports (w i), splice i X y ∈ V S w) ∧ ∃ y, splice i X y ∈ V S w := by
  obtain ⟨v,hv⟩ := Y.realizes hw
  have hu : ∀ y ∈ Y.A.supports (w i), splice i X y ∈ V S w :=
    fun _ hy => H S w hw _ (Y.image_splice ho hy)
  exact ⟨hu,v i,hu _ (hv i)⟩

theorem image_ball (ho : Y.imageOuter C D K h S w i G X Q ≠ 0)
    (hw : w ∈ Y.surviving r Z S)
    {d : ℝ} {c : SlotSites S}
    (hu : ∀ X' : SlotSites S, (∀ j, X' j ∈ Y.A.supports (w j)) → dist X' c < d) :
    Function.support (Y.A.m (w i)).f ⊆ Metric.closedBall (c i) d ∧
    ∃ y, splice i X y ∈ Metric.closedBall c d := by
  obtain ⟨v,hv⟩ := Y.realizes hw
  refine ⟨fun y hy => Metric.mem_closedBall.mpr ?_,v i,
    Metric.mem_closedBall.mpr (hu _ (Y.image_splice ho (hv i))).le⟩
  have hh := hu _ (Y.image_splice ho (subset_tsupport _ hy))
  exact (splice_same i X y) ▸ (dist_le_pi_dist (splice i X y) c i).trans hh.le

end Mesh
end Polygon.Transfer.NormalForm.Sectors

