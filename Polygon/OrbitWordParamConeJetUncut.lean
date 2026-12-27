import Polygon.OrbitWordParamConeJetCompact

/-! # Uniform differentiated dephasing on both adjacent closed supports -/


noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}


variable {X Y : Set Plane} {V : Bool → Set Rays} {T d a : ℝ} {W : Slab}

def wallAmplitude (W : Slab) (i : Fin N) (h p t : ℝ) (u : SceneDomain N) :=
  (phase (p/h*(cornerTime u.1 i u.2.1 u.2.2-t)))⁻¹ *
    wallKernel W i u.1 u.2.1 u.2.2 h p t

set_option maxHeartbeats 500000 in
theorem supportBox_amplitude (hn : 3 ≤ N) (hX : IsCompact X) (hY : IsCompact Y)
    (hv : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (he : ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ X, ∀ y ∈ Y,
      ∀ b, readings i x y z b ∈ V b)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → ∀ x ∈ X ∩ interior K.pts, ∀ y ∈ Y ∩ interior K.pts,
      ∀ h p t : ℝ, 0 < h → h ≤ 1 → ε ≤ |p| →
        ContDiffAt ℝ ∞ (wallAmplitude W i h p t) (z,x,y) ∧
        ‖iteratedFDeriv ℝ j (wallAmplitude W i h p t) (z,x,y)‖ ≤ M := by
  obtain ⟨a,ha,hp,_⟩ := supportBox_legal hn hX hY hv he
  have ht : interior {z : space N | ∀ x y, ContDiffAt ℝ ∞ (siteScene i) (z,x,y)} ∈ 𝓝 (0:space N) :=
    interior_mem_nhds.mpr (siteScene_smooth hn i)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  let b := min a r
  have hsub : supportBox i X Y b ⊆ supportBox i X Y a := fun _ hu =>
    ⟨⟨closedBall_subset_closedBall (min_le_left _ _) hu.1.1,hu.1.2⟩,hu.2⟩
  have hp' (e) : MapsTo (wallReading i e) (closure (supportBox i X Y b)) (V e) :=
    fun _ hu => hp e (closure_mono hsub hu)
  have hs' := wallReading_open (i:=i) (a:=b) hX hY hv
    ((closedBall_subset_closedBall (min_le_right a r)).trans hs) hp'
  obtain ⟨M,hM,hm⟩ := strict_amplitude (P:=wallReading i) hv hw (supportBox_compact (i:=i) (a:=b) hX hY) hp' hs'
    (fun _ => rfl) hε j
  refine ⟨M,hM,?_⟩
  filter_upwards [closedBall_mem_nhds (0:space N) (show 0 < b from lt_min ha hr),
    siteScene_smooth hn i] with z hz hd K G x hx y hy h p t hh hu hq
  have hi : Inside (siteScene i (z,x,y)) := siteScene_inside G hx.2 hy.2
  have hv' : (z,x,y) ∈ supportBox i X Y b := ⟨⟨hz,hx.1,hy.1⟩,hi⟩
  obtain ⟨hf,hb⟩ := hm _ (subset_closure hv') h p t hh hu hq
  have he' : wallAmplitude W i h p t =ᶠ[𝓝 (z,x,y)] W.exactAmplitude (wallReading i) h p t := by
    filter_upwards [(hd x y).continuousAt.eventually (inside_open hi)] with u hu'
    have hl : arrival (wallReading i) u = cornerTime u.1 i u.2.1 u.2.2 := siteScene_length u
    rw [wallAmplitude,exactAmplitude,hl,wallReading_exact hu']
  refine ⟨hf.congr_of_eventuallyEq he',?_⟩
  rw [(he'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  exact hb

end Polygon.Transfer.NormalForm.Sectors
