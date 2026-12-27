import Polygon.OrbitHexWaveSommerfeldSlotSlice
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
    {Z : Slab} {x : space N} {h s : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}

theorem outer_support (ho : Y.slotOuter Z C D x h s S w i X Q ≠ 0) :
    (∀ j, j ≠ i → splice i X 0 j ∈ interior (domain hn hR x h s).pts ∧
      splice i X 0 j ∈ Y.A.supports (w j)) ∧
    ∀ j, ((S.label j).bandpass C D).band.weight (Q j) ≠ 0 := by
  unfold slotOuter at ho
  have hu := left_ne_zero_of_mul (left_ne_zero_of_mul ho)
  have hm := left_ne_zero_of_mul hu
  have hf := right_ne_zero_of_mul hu
  constructor
  · let K := domain hn hR x h s
    have hx : X ∈ {U : Fin S.degree → Plane | ∀ j, j ≠ i → splice i U 0 j ∈ interior K.pts} := by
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

lemma outer_splice (ho : Y.slotOuter Z C D x h s S w i X Q ≠ 0)
    {y : Plane} (hy : y ∈ Y.A.supports (w i)) :
    ∀ j, splice i X y j ∈ Y.A.supports (w j) := by
  intro j
  by_cases hj : j = i
  · rwa [hj,splice_same]
  rw [splice_other hj]
  exact ((Y.outer_support ho).1 j hj).2

theorem outer_enclosed (ho : Y.slotOuter Z C D x h s S w i X Q ≠ 0)
    {V : Y.SlotRegions} (H : Y.Encloses r Z V) (hw : w ∈ Y.surviving r Z S) :
    (∀ y ∈ Y.A.supports (w i), splice i X y ∈ V S w) ∧ ∃ y, splice i X y ∈ V S w := by
  obtain ⟨v,hv⟩ := Y.realizes hw
  have hu : ∀ y ∈ Y.A.supports (w i), splice i X y ∈ V S w :=
    fun _ hy => H S w hw _ (Y.outer_splice ho hy)
  exact ⟨hu,v i,hu _ (hv i)⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors

