import Polygon.OrbitHexWaveSommerfeldSlotFormula
import Polygon.OrbitHexWaveSommerfeldSlotRestriction

/-! A single compact positive frequency interval works for all labels,
all schedules, all mesh sizes and all moving polygons. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Transfer Set

variable {C D : Cutoff}

lemma TimeSlot.bandpass_subset (H : Surrounds D C) (a : TimeSlot) {p : ℝ}
    (h : (a.bandpass C D).band.weight p ≠ 0) : D.band.weight p ≠ 0 := by
  have hc : C.band.weight p ≠ 0 → D.band.weight p ≠ 0 := by
    intro hp hd
    have ht := H.plateau p hp
    simp [Cutoff.chi,hd] at ht
  cases a with
  | test => exact hc h
  | ordinary i =>
    cases i with
    | empty => exact h
    | wide => exact left_ne_zero_of_mul (show D.band.weight p * D.chi 3 p ^ 1 ≠ 0 from h)
    | final => exact hc h

theorem bandpass_interval (H : Surrounds D C) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ (i : TimeSlot) (p : ℝ),
      (i.bandpass C D).band.weight p ≠ 0 → p ∈ Icc a b := by
  obtain ⟨a,ha,h₁⟩ := H.away
  obtain ⟨b,h₂⟩ := D.band.compact.isCompact.bddAbove
  have h (p) (hp : D.band.weight p ≠ 0) : p ∈ Icc a b :=
    ⟨h₁ p hp,h₂ (subset_tsupport _ hp)⟩
  obtain ⟨p,hp⟩ := D.band.nonzero
  exact ⟨a,b,ha,(h p hp).1.trans (h p hp).2,fun i x hx =>
    h x (i.bandpass_subset H hx)⟩

end Polygon.Hexagon.Packet.Spectral.Window

namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {C D : Cutoff} {r : ℝ}

namespace Mesh
variable (Y : Mesh P)

def slotBox (r a b : ℝ) (K : Body) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  {z : CycleSpace S.degree | ∀ i, z.1 i ∈ interior K.pts ∧ z.1 i ∈ Y.A.supports (w i) ∧
    InteriorCut N (r/2) (z.1 i) ∧ z.2 i ∈ Icc a b}

theorem slot_box (H : Surrounds D C) (hε : 4 * Y.ε ≤ r) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ (Z : Slab) (x : space N) (h s : ℝ)
      (S : Window.Schedule (P.n+1)), ∀ w ∈ Y.surviving r Z S,
      Function.support (Y.slotField Z C D x h s S w) ⊆
        Y.slotBox r a b (domain hn hR x h s) S w := by
  obtain ⟨a,b,ha,hb,h⟩ := bandpass_interval H
  refine ⟨a,b,ha,hb,fun Z x u s S w hw z hz i => ?_⟩
  classical
  have hf := (Finset.mem_filter.mp hw).2.1
  obtain ⟨hi,hj,hk⟩ := Y.slot_field_support (C:=C) (D:=D) (S:=S) (w:=w)
    (Z:=Z) (x:=x) (h:=u) (s:=s) (z:=z) hz i
  exact ⟨hi,hj,Y.far_support hε (hf i) hj,h _ _ hk⟩

theorem slot_box_integral (H : Surrounds D C) (hε : 4 * Y.ε ≤ r) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ (Z : Slab) (V : Y.SlotRegions),
      Y.Encloses r Z V → ∀ x : space N,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ S : Window.Schedule (P.n+1),
      ∀ w ∈ Y.surviving r Z S, Y.slotIntegral Z C D x h s S w =
        ∫ z in {z : CycleSpace S.degree | z.1 ∈ V S w} ∩
          Y.slotBox r a b (domain hn hR x h s) S w, Y.slotField Z C D x h s S w z := by
  obtain ⟨a,b,ha,hb,h⟩ := Y.slot_box H hε
  refine ⟨a,b,ha,hb,fun Z V hv x => ?_⟩
  filter_upwards [Y.slot_field Z C D x] with u he s hs S w hw
  refine (he s hs S w).2.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro z hz
  by_contra hh
  have hm := h Z x u s S w hw (show z ∈ Function.support _ from hh)
  exact hz ⟨hv S w hw _ (fun i => (hm i).2.1),hm⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors

