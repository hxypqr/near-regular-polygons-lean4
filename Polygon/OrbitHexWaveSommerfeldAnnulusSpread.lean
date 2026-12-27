import Polygon.OrbitHexWaveSommerfeldAnnulusMask
import Polygon.OrbitSpatialSupportMask
import Polygon.OrbitRoutePromptCauchy

/-! A support projection on the output puts the actual operator into
the radial estimate simultaneously on every angle and both sheets. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}

omit [NeZero N] in
lemma support_mask (A : Layout N) (j : Fin A.count) : Mask (A.supportMask j) where
  meas := measurable_const.indicator (isClosed_tsupport _).measurableSet
  bound x := by
    by_cases hx : x ∈ A.supports j <;> simp [Layout.supportMask,hx]

lemma active_kernel {K : Body} {z : space N} {h : ℝ} {x y : Plane}
    (hxy : Annulus.gate (Y.A.supportMask (w (previous i)))
      (Y.slotKernel K z Z C D h (S.label i,w i)) x y ≠ 0) :
    x ∈ Y.A.supports (w (previous i)) ∧ y ∈ Y.A.supports (w i) ∧
    centerFrame z (Y.A.edge (w i)) x ∈ Sector.cone (Tail.Fan.delta z (Y.A.edge (w i))) ∧
    centerFrame z (Y.A.edge (w i)) y ∈ Sector.cone (Tail.Fan.delta z (Y.A.edge (w i))) := by
  refine ⟨?_,?_,?_⟩
  · by_contra hx
    exact hxy (by simp [Annulus.gate,Layout.supportMask,hx])
  · apply subset_tsupport
    intro hy
    apply hxy
    by_cases h₀ : x ∈ interior K.pts <;>
      simp [Annulus.gate,slotKernel,Layout.kernel,Region.slabKernel,h₀,hy]
  by_contra he
  apply hxy
  by_cases h₀ : x ∈ interior K.pts <;>
    simp [Annulus.gate,slotKernel,Layout.kernel,Region.slabKernel,h₀,Region.waveKernel,
      Region.waveDensity,Sector.Test.weakKernel,Sector.Test.field,Sector.retardedPair,he]

lemma Shielded.spread (H : Y.Shielded Z S w i) (hc : Away C) (hd : Away D) :
    ∃ M B : ℝ, 0 < M ∧ 0 < B ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → ∀ h ∈ Ioc (0:ℝ) 1,
      Spread (centerFrame z (Y.A.edge (w i))) (Tail.Fan.delta z (Y.A.edge (w i)))
        B h (elapsed P S i) M (Annulus.gate (Y.A.supportMask (w (previous i)))
          (Y.slotKernel K z Z C D h (S.label i,w i))) := by
  obtain ⟨M,hM,he⟩ := H.cauchy hc hd
  obtain ⟨U,hU,_,hv⟩ := H.compact_visits
  obtain ⟨B,hB⟩ := hU.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hr : 0 < max 0 B + 1 := by positivity
  refine ⟨M,_,hM,hr,?_⟩
  filter_upwards [he,hv] with z hz hu
  intro K G h hh
  let e := Y.A.edge (w i)
  have hm := center_preserving z e
  refine ⟨hm,hm.measurable.measurableEmbedding ?_,G.gap _,hr,hh,hM,?_⟩
  · intro x y hxy
    exact dist_eq_zero.mp (by rw [←center_dist z e x y,hxy,dist_self])
  intro x y hxy
  obtain ⟨hx,hy,hx',hy'⟩ := active_kernel hxy
  have hb := hB _ (hu x hx y hy false)
  change ‖(‖centerFrame z e x‖,‖centerFrame z e y‖)‖ ≤ B at hb
  rw [Prod.norm_def,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _)] at hb
  have hb' : B ≤ max 0 B + 1 := (le_max_right _ _).trans (lt_add_one _).le
  refine ⟨hx',hy',(le_max_left ..).trans (hb.trans hb'),(le_max_right ..).trans
    (hb.trans hb'),?_⟩
  rw [point_lens,point_lens]
  exact (gate_bound (support_mask ..) _ x y).trans (hz G x hx y hy h hh)

end Polygon.Transfer.NormalForm.Sectors.Mesh

