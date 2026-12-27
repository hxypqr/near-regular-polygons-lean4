import Polygon.OrbitWordParamConeSlotEstimate
import Polygon.OrbitHexWaveSommerfeldImageIntegrable

/-! # A slot integral is a finite sum of reflection integrals up to any power of h -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N n : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {len : ℝ} {P : Subdivision hn hR len} {C D : Cutoff} {K : Body} {ρ d : ℝ}

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (L : Fin (S.degree+1) → Beam N)



lemma reflected_integrable (C D : Cutoff) (K : Body) (p : space N) (h : ℝ)
    (l : Fin (S.degree+1) → Beam.Image) :
    Integrable (Y.imageField C D K h S w (Y.reflected Z S L p h l)) := by
  refine Y.image_integrable C D K h S w _ (fun i =>
    (L i).signed_meas (l i) _ _ _ _) ?_
  intro i
  obtain ⟨M,hM,hm⟩ := Beam.signed_cost (N:=N) (Y.slotApertures Z S i)
  exact ⟨M,hM,fun x y q => hm _ _ _ x y h q _⟩

theorem slot_reflections (H : Surrounds D C)
    (he : ∀ i, (L i).edge = Y.A.edge (w i))
    (hp : Beam.Prepared L ρ d) (hw : Beam.Narrow L ρ (Y.slotApertures Z S))
    (hx : Y.coversBeams S w L d) (x : space N) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ‖Y.slotIntegral Z C D x h s S w -
        ∑ l ∈ Beam.choices L, Y.imageIntegral C D (domain hn hR x h s) h S w
          (Y.reflected Z S L (h • s • x) h l)‖ ≤ B*h^k := by
  obtain ⟨M,hm⟩ := Y.slot_amplitude C D S w
  have hM : 0 ≤ M := (integral_nonneg (fun _ => norm_nonneg _)).trans (hm R 0).2
  obtain ⟨B,hB,hb⟩ := Y.slot_beam_estimate Z S w L H he hp hw hx x k
  refine ⟨M*B,mul_nonneg hM hB,?_⟩
  filter_upwards [hb,Y.slot_field Z C D x,self_mem_nhdsWithin] with h hh he (hpos : 0 < h) s hs
  have hi := Y.reflected_integrable Z S w L C D (domain hn hR x h s) (h • s • x) h
  obtain ⟨ha,hu⟩ := hm (domain hn hR x h s) (h • s • x)
  obtain ⟨hf,heq⟩ := he s hs S w
  rw [heq]
  unfold imageIntegral
  rw [←integral_finsetSum _ (fun i _ => hi i)]
  exact Beam.weighted_integral ha hu hf
    (integrable_finsetSum _ (fun i _ => hi i)) hB hpos k (hh s hs)

end Polygon.Transfer.NormalForm.Sectors.Mesh
