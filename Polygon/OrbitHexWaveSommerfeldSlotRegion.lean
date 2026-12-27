import Polygon.OrbitHexWaveSommerfeldSlotSupport
import Polygon.OrbitSpatialScalarTrace

/-! Every surviving word may be evaluated on any neighborhood
containing its mask support. The restriction is exact. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}
namespace Mesh

variable (Y : Mesh P) {S : Window.Schedule (P.n+1)} {r : ℝ} {Z : Slab}

abbrev SlotSites (S : Window.Schedule (P.n+1)) := Fin (S.degree+1) → Plane

def slotField (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  (Y.slotPacket C D (domain hn hR x h s) (h • s • x) S w).density (Y.slotApertures Z S) h

theorem slot_field (Z : Slab) (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ S : Window.Schedule (P.n+1),
      ∀ w : Y.SlotWord S, Integrable (Y.slotField Z C D x h s S w) ∧
      Y.slotIntegral Z C D x h s S w = ∫ z, Y.slotField Z C D x h s S w z := by
  filter_upwards [Y.slot_joint Z C D x] with h hj s hs S w
  have he : Y.slotField Z C D x h s S w = Y.slotJoint Z C D x h s S w :=
    funext (fun z => (Y.slot_packet_eq Z C D x h s S w z).symm)
  rw [he]
  exact hj s hs S w

lemma slot_field_support {C D : Cutoff} {x : space N} {h s : ℝ} {w : Y.SlotWord S}
    {z : CycleSpace S.degree} (hz : Y.slotField Z C D x h s S w z ≠ 0)
    (i : Fin (S.degree+1)) :
    z.1 i ∈ interior (domain hn hR x h s).pts ∧ z.1 i ∈ Y.A.supports (w i) ∧
      ((S.label i).bandpass C D).band.weight (z.2 i) ≠ 0 := by
  unfold slotField Slab.Configuration.density at hz
  exact Y.slot_support (left_ne_zero_of_mul hz) i

theorem slot_restrict (Z : Slab) (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ S : Window.Schedule (P.n+1),
      ∀ (w : Y.SlotWord S) (U : Set (SlotSites S)),
      (∀ X, (∀ i, X i ∈ Y.A.supports (w i)) → X ∈ U) →
      IntegrableOn (Y.slotField Z C D x h s S w) {z | z.1 ∈ U} ∧
      Y.slotIntegral Z C D x h s S w =
        ∫ z in {z : CycleSpace S.degree | z.1 ∈ U}, Y.slotField Z C D x h s S w z := by
  filter_upwards [Y.slot_field Z C D x] with h hj s hs S w U hu
  obtain ⟨hi,he⟩ := hj s hs S w
  refine ⟨hi.integrableOn,he.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm⟩
  intro z hz
  by_contra hd
  exact hz (hu _ (fun i => (Y.slot_field_support hd i).2.1))

abbrev SlotRegions := ∀ S : Window.Schedule (P.n+1), Y.SlotWord S → Set (SlotSites S)

def Encloses (r : ℝ) (Z : Slab) (V : Y.SlotRegions) :=
  ∀ S, ∀ w ∈ Y.surviving r Z S, ∀ X, (∀ i, X i ∈ Y.A.supports (w i)) → X ∈ V S w

theorem enclosures {J : Window.Schedule (P.n+1) → Type}
    {U : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) → J S → Set (SlotSites S)}
    (H : localizedCover Y r Z J U) :
    ∃ V : Y.SlotRegions, Y.Encloses r Z V ∧
      ∀ S, ∀ w ∈ Y.surviving r Z S, ∃ j, V S w = U S (Y.A.edge ∘ w) j := by
  classical
  choose j hj using H
  let V : Y.SlotRegions := fun S w =>
    if hw : w ∈ Y.surviving r Z S then U S (Y.A.edge ∘ w) (j S w hw) else ∅
  refine ⟨V,fun S w hw X hx => ?_,fun S w hw => ⟨j S w hw,?_⟩⟩
  · simpa only [V,dif_pos hw] using hj S w hw X hx
  simp only [V,dif_pos hw]

end Mesh
end Polygon.Transfer.NormalForm.Sectors

