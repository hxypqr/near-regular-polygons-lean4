import Polygon.OrbitWordParamConeSlotFields
import Polygon.OrbitWordParamConeSlotMixedPrepared

/-! # Reflection words with all singular legs retained exactly -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N n : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {len : ℝ} {P : Subdivision hn hR len} {C D : Cutoff} {K : Body} {ρ d : ℝ}

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (L : Fin (S.degree+1) → Beam N)


variable (A : Finset (Fin (S.degree+1)))

def partialPath (p : space N) (h : ℝ) (l : Fin (S.degree+1) → Beam.Image) : Pulse S :=
  Beam.mixed L A (Y.slotApertures Z S) p h (beamTimes P S) l

lemma mixed_sum (C D : Cutoff) (K : Body) (p : space N) (h : ℝ)
    (z : CycleSpace S.degree) :
    (∑ l ∈ Fintype.piFinset (Beam.labels L A), Y.imageField C D K h S w (Y.partialPath Z S L A p h l) z) =
      (Y.slotPacket C D K p S w).amplitude z *
      ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) *
      Beam.mixedPaths L A (Y.slotApertures Z S) p (fun i => z.1 (previous i)) z.1 h z.2 (beamTimes P S) := by
  rw [Beam.mixedPaths,Finset.mul_sum]
  rfl

theorem slot_mixed_estimate (H : Surrounds D C)
    (he : ∀ i, (L i).edge = Y.A.edge (w i))
    (hp : Beam.MixedPrepared L A ρ d) (hw : Beam.Narrow L ρ (Y.slotApertures Z S))
    (hx : Y.coversBeams S w L d) (x : space N) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ z : CycleSpace S.degree,
      ‖Y.slotField Z C D x h s S w z -
        ∑ l ∈ Fintype.piFinset (Beam.labels L A), Y.imageField C D (domain hn hR x h s) h S w
          (Y.partialPath Z S L A (h • s • x) h l) z‖ ≤
      ‖(Y.slotPacket C D (domain hn hR x h s) (h • s • x) S w).amplitude z‖ * (B*h^k) := by
  obtain ⟨a,b,ha,hb,hab⟩ := bandpass_interval H
  obtain ⟨B,hB,hc⟩ := hp _ hw a b ha (ha.le.trans hb) (k+(S.degree+1))
  refine ⟨B,hB,?_⟩
  filter_upwards [Cone.along_arc x hc,Cone.along_arc x (normal_data hn hR),
    self_mem_nhdsWithin,(eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h hh hG (hpos : 0 < h) hle s hs z
  rw [slot_formula,Y.bare_actual Z S w L he,Y.mixed_sum]
  apply Beam.weight_bound hB hpos
  intro hz
  obtain ⟨hi,hp'⟩ := Y.support_inside S w L hx ha hab
    (K:=domain hn hR x h s) (p:=h • s • x) (z:=z) hz
  exact hh s hs (hG s hs) _ _ hi h ⟨hpos,hle⟩ _ hp' _
end Polygon.Transfer.NormalForm.Sectors.Mesh
