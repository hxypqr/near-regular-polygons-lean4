import Polygon.OrbitWordParamConeSlotFields

/-! # Uniform field error, with the normalization loss and the moving domain included -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N n : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {len : ℝ} {P : Subdivision hn hR len} {C D : Cutoff} {K : Body} {ρ d : ℝ}

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (L : Fin (S.degree+1) → Beam N)


theorem slot_beam_estimate (H : Surrounds D C)
    (he : ∀ i, (L i).edge = Y.A.edge (w i))
    (hp : Beam.Prepared L ρ d) (hw : Beam.Narrow L ρ (Y.slotApertures Z S))
    (hx : Y.coversBeams S w L d) (x : space N) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ z : CycleSpace S.degree,
      ‖Y.slotField Z C D x h s S w z -
        ∑ l ∈ Beam.choices L, Y.imageField C D (domain hn hR x h s) h S w
          (Y.reflected Z S L (h • s • x) h l) z‖ ≤
      ‖(Y.slotPacket C D (domain hn hR x h s) (h • s • x) S w).amplitude z‖ * (B*h^k) := by
  obtain ⟨a,b,ha,hb,hab⟩ := bandpass_interval H
  obtain ⟨B,hB,hc⟩ := hp _ hw a b ha (ha.le.trans hb) (k+(S.degree+1))
  refine ⟨B,hB,?_⟩
  filter_upwards [Cone.along_arc x hc,Cone.along_arc x (normal_data hn hR),
    self_mem_nhdsWithin,(eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h hh hG (hpos : 0 < h) hle s hs z
  rw [slot_formula,Y.bare_actual Z S w L he,Y.reflected_sum]
  apply Beam.weight_bound hB hpos
  intro hz
  obtain ⟨hi,hp'⟩ := Y.support_inside S w L hx ha hab
    (K:=domain hn hR x h s) (p:=h • s • x) (z:=z) hz
  exact hh s hs (hG s hs) _ _ hi h ⟨hpos,hle⟩ _ hp' _
end Polygon.Transfer.NormalForm.Sectors.Mesh
