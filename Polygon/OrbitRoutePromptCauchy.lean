import Polygon.OrbitRoutePromptWave

/-! # A physical Cauchy bound on the actual masks of each strict slot -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}

theorem Shielded.cauchy (H : Y.Shielded Z S w i) (hc : Away C) (hd : Away D) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i), ∀ h ∈ Ioc (0:ℝ) 1,
        ‖Y.slotKernel K z Z C D h (S.label i,w i) x y‖ ≤ M *
          (1 + CornerRate.Angle.Sommerfeld.cauchy h
            (cornerTime z (Y.A.edge (w i)) x y - elapsed P S i)) := by
  obtain ⟨d,V,hw,hV,hv⟩ := H
  obtain ⟨M,hM,hm⟩ := strict_wave hV hw (TimeSlot.bandpass_away hc hd (S.label i))
  refine ⟨M,hM,?_⟩
  filter_upwards [hv] with z hz
  intro K G x hx y hy h hh
  let e := Y.A.edge (w i)
  have he := hm _ (G.gap e) _ _ (hz x hx y hy) h hh.1 (elapsed P S i)
  rw [point_lens,point_lens] at he
  simp only [slotKernel,Layout.kernel,Region.slabKernel]
  by_cases h₀ : x ∈ interior K.pts
  · obtain ⟨u,hu,hf⟩ := Y.fine.smooth.values (w i) y
    rw [indicator_of_mem h₀,hf,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu.2).trans he
  rw [indicator_of_notMem h₀,norm_zero]
  exact (norm_nonneg _).trans he

end Polygon.Transfer.NormalForm.Sectors.Mesh
