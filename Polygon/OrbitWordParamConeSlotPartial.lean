import Polygon.OrbitWordParamConeSlotMixedFields
import Polygon.OrbitHexWaveSommerfeldImageIntegrable

/-! # Partial expansion inside the actual spatial and frequency integral -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N n : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {len : ℝ} {P : Subdivision hn hR len} {C D : Cutoff} {K : Body} {ρ d : ℝ}

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (L : Fin (S.degree+1) → Beam N)


variable (A : Finset (Fin (S.degree+1)))

lemma partial_integrable (C D : Cutoff) {p : space N} (G : Tail.Fan.NormalData K p)
    (h : ℝ) (l : Fin (S.degree+1) → Beam.Image) :
    Integrable (Y.imageField C D K h S w (Y.partialPath Z S L A p h l)) := by
  refine Y.image_integrable C D K h S w _ (Beam.mixed_meas L A _ G h _ l) ?_
  intro i
  by_cases he : i ∈ A
  · obtain ⟨M,hM,hm⟩ := Beam.signed_cost (N:=N) (Y.slotApertures Z S i)
    refine ⟨M,hM,fun x y q => ?_⟩
    simp only [partialPath,Beam.mixed,if_pos he]
    exact hm _ _ _ x y h q _
  have hδ := G.gap (L i).edge
  obtain ⟨M,hM,hm⟩ := (Y.slotApertures Z S i).universal (sub_pos.mpr hδ.2)
  refine ⟨M,hM,fun x y q => ?_⟩
  simp only [partialPath,Beam.mixed,if_neg he,Beam.actual_eq]
  exact hm _ hδ le_rfl _ _ _ _ _

theorem slot_mixed (H : Surrounds D C)
    (he : ∀ i, (L i).edge = Y.A.edge (w i))
    (hp : Beam.MixedPrepared L A ρ d) (hw : Beam.Narrow L ρ (Y.slotApertures Z S))
    (hx : Y.coversBeams S w L d) (x : space N) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ‖Y.slotIntegral Z C D x h s S w -
        ∑ l ∈ Fintype.piFinset (Beam.labels L A), Y.imageIntegral C D (domain hn hR x h s) h S w
          (Y.partialPath Z S L A (h • s • x) h l)‖ ≤ B*h^k := by
  obtain ⟨M,hm⟩ := Y.slot_amplitude C D S w
  have hM : 0 ≤ M := (integral_nonneg (fun _ => norm_nonneg _)).trans (hm R 0).2
  obtain ⟨B,hB,hb⟩ := Y.slot_mixed_estimate Z S w L A H he hp hw hx x k
  refine ⟨M*B,mul_nonneg hM hB,?_⟩
  filter_upwards [hb,Y.slot_field Z C D x,Cone.along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h hh he hg (hpos : 0 < h) s hs
  have hi := Y.partial_integrable Z S w L A C D (K:=domain hn hR x h s) (hg s hs) h
  obtain ⟨ha,hu⟩ := hm (domain hn hR x h s) (h • s • x)
  obtain ⟨hf,heq⟩ := he s hs S w
  rw [heq]
  unfold imageIntegral
  rw [←integral_finsetSum _ (fun i _ => hi i)]
  exact Beam.weighted_integral ha hu hf
    (integrable_finsetSum _ (fun i _ => hi i)) hB hpos k (hh s hs)

end Polygon.Transfer.NormalForm.Sectors.Mesh
