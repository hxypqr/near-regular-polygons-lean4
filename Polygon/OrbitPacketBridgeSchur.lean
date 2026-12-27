import Polygon.OrbitPacketBridgeMobile

/-! # Uniform Schur estimates for the moving restricted operators

The strict wave estimate on the two fixed supports persists when each
is replaced by a smaller moving support and a contracting multiplier. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff

set_option maxHeartbeats 1400000 in
theorem Shielded.mobile_schur (H : Y.Shielded Z S w i) (F : Mobile Y Z)
    (hc : Away C) (hd : Away D) (J : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ hF : F.Ready z,
      ∀ h ∈ Ioc (0:ℝ) 1,
      let X := (F.place z hF).restrictedOp Z C D z h S w i
      ‖X‖ ≤ B ∧ Square X (B/h) ∧
        ∀ a : ℝ, 0 < a → ∀ u v : FilterMask,
          Annulus.Slices u (centerFrame z (Y.A.edge (w i))) (2*a) J →
          Annulus.Slices v (centerFrame z (Y.A.edge (w i))) (2*a) J →
          ‖u.multiplier * X * v.multiplier‖ ≤ B*a ∧
            Square (u.multiplier * X * v.multiplier) (B*a^2/h) := by
  obtain ⟨U,hU,_,hv⟩ := H.compact_visits
  obtain ⟨B,hB⟩ := hU.exists_bound_of_continuousOn continuous_snd.continuousOn
  obtain ⟨d,V,hw,hV,he⟩ := H
  obtain ⟨M,hM,hm⟩ := strict_wave hV hw (TimeSlot.bandpass_away hc hd (S.label i))
  have hr : 0 < max 0 B + 1 := by positivity
  refine ⟨_,multiCost_pos hr hM (show (0:ℝ) < 2 by norm_num) J,?_⟩
  filter_upwards [hv,he,normal_data hn hR] with z hu hz G hF h hh
  let K := body hn hR z
  let Y' := F.place z hF
  let e := Y.A.edge (w i)
  obtain ⟨hk,ha⟩ := Y'.slot_kernels hF.valid G hF.double hc hd hh.1 (S.label i,w i)
  have hs : Spread (centerFrame z e) (Tail.Fan.delta z e) (max 0 B + 1) h (elapsed P S i) M
      (Annulus.gate (Y'.A.supportMask (w (previous i)))
        (Y'.slotKernel K z Z C D h (S.label i,w i))) := by
    have hp := center_preserving z e
    refine ⟨hp,hp.measurable.measurableEmbedding ?_,G.gap _,hr,hh,hM,?_⟩
    · intro x y hxy
      exact dist_eq_zero.mp (by rw [←center_dist z e x y,hxy,dist_self])
    intro x y hxy
    obtain ⟨hx,hy,hx',hy'⟩ := active_kernel (Y:=Y') (w:=w) (i:=i) hxy
    have hx₀ := hF.support _ hx
    have hy₀ := hF.support _ hy
    have hb := hB _ (hu x hx₀ y hy₀ false)
    change ‖(‖centerFrame z e x‖,‖centerFrame z e y‖)‖ ≤ B at hb
    rw [Prod.norm_def,Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _)] at hb
    have hb' : B ≤ max 0 B + 1 := (le_max_right _ _).trans (lt_add_one _).le
    refine ⟨hx',hy',(le_max_left ..).trans (hb.trans hb'),(le_max_right ..).trans
      (hb.trans hb'),?_⟩
    refine (gate_bound (support_mask ..) _ x y).trans ?_
    have he' := hm _ (G.gap e) _ _ (hz x hx₀ y hy₀) h hh.1 (elapsed P S i)
    simp only [slotKernel,Layout.kernel,Region.slabKernel]
    by_cases h₀ : x ∈ interior K.pts
    · obtain ⟨u,hu,hf⟩ := Y'.fine.smooth.values (w i) y
      rw [indicator_of_mem h₀,hf,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu.2).trans he'
    rw [indicator_of_notMem h₀,norm_zero]
    exact (norm_nonneg _).trans he'
  exact hs.group (gate_control (support_mask ..) hk) (gate_acts _ ha)
    (show (0:ℝ) < 2 by norm_num) J

end Polygon.Transfer.NormalForm.Sectors.Mesh
