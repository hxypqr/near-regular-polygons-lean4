import Polygon.OrbitHexWaveSommerfeldSlotPacket

/-! Location of every cut and every frequency in a contributing word
of the exterior expansion. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

namespace Mesh

variable (Y : Mesh P) {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {r : ℝ} {C D : Cutoff} {Z : Slab} {x : space N} {h s : ℝ}

lemma slot_far (hw : Y.slotWeight r (S:=S) w ≠ 0) (i : Fin (S.degree+1)) :
    ¬ Y.nearTip r (w i) := by
  intro hi
  apply hw
  unfold slotWeight
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [farMask,hi])

lemma slot_support {K : Body} {p : space N} {z : CycleSpace S.degree}
    (hz : (Y.slotPacket C D K p S w).amplitude z ≠ 0) (i : Fin (S.degree+1)) :
    z.1 i ∈ interior K.pts ∧ z.1 i ∈ Y.A.supports (w i) ∧
      ((S.label i).bandpass C D).band.weight (z.2 i) ≠ 0 := by
  by_cases hm : z.1 ∈ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)
  · simp only [slotPacket,indicator_of_mem hm] at hz
    refine ⟨hm _ (mem_univ _),subset_tsupport _ ?_,?_⟩
    · intro he
      exact left_ne_zero_of_mul hz (Finset.prod_eq_zero (Finset.mem_univ i) he)
    · intro he
      apply right_ne_zero_of_mul hz
      unfold slotFrequency
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Cutoff.chi,he,zero_mul,Complex.ofReal_zero])
  simp [slotPacket,hm] at hz

theorem slot_joint_support {z : CycleSpace S.degree}
    (hf : ∀ i, ¬ Y.nearTip r i → ∀ y ∈ Y.A.supports i, InteriorCut N (r/2) y)
    (hz : Y.slotWeight r (S:=S) w * Y.slotJoint Z C D x h s S w z ≠ 0)
    (i : Fin (S.degree+1)) :
    z.1 i ∈ interior (domain hn hR x h s).pts ∧ z.1 i ∈ Y.A.supports (w i) ∧
      InteriorCut N (r/2) (z.1 i) ∧ ((S.label i).bandpass C D).band.weight (z.2 i) ≠ 0 := by
  rw [slot_packet_eq,Slab.Configuration.density] at hz
  obtain ⟨ha,hb,hc⟩ := Y.slot_support (S:=S) (w:=w) (C:=C) (D:=D)
    (K:=domain hn hR x h s) (p:=h • s • x) (z:=z)
    (left_ne_zero_of_mul (right_ne_zero_of_mul hz)) i
  exact ⟨ha,hb,hf _ (Y.slot_far (S:=S) (w:=w) (r:=r) (left_ne_zero_of_mul hz) i) _ hb,hc⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors

