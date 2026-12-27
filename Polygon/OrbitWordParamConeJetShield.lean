import Polygon.OrbitWordParamConeJetMasked

/-! # The actual pair of masks and the strict-slot residual -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}

def masksAt (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (u : SceneDomain N) :=
  (Y.A.m (w (previous i))).f u.2.1 * (Y.A.m (w i)).f u.2.2

lemma masksAt_smooth : ContDiff ℝ ∞ (Y.masksAt S w i) :=
  ((Y.fine.smooth.smooth _).comp contDiff_snd.fst).mul
    ((Y.fine.smooth.smooth _).comp contDiff_snd.snd)

lemma masksAt_support (u : SceneDomain N) (hu : Y.masksAt S w i u ≠ 0) :
    u.2.1 ∈ Y.A.supports (w (previous i)) ∧ u.2.2 ∈ Y.A.supports (w i) :=
  ⟨subset_tsupport _ (left_ne_zero_of_mul hu),subset_tsupport _ (right_ne_zero_of_mul hu)⟩

def slotResidual (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (h p t : ℝ) :=
  Y.masksAt S w i * tipResidual (Y.slotApertures Z S i) (Y.A.edge (w i)) h p t

theorem Shielded.spatial_expansion (H : Y.Shielded Z S w i) :
    let W := Y.slotApertures Z S i
    let e := Y.A.edge (w i)
    let X := Y.A.supports (w (previous i))
    let B := Y.A.supports (w i)
    ∃ (a : ℝ) (A : ℕ → SceneDomain N → ℂ),
      0 < a ∧ (∀ k, Jet.Uniform (closure (supportBox e X B a)) (fun _ => A k)) ∧
      (∀ u ∈ supportBox e X B a, A 0 u = vertexLead W e u) ∧
      ∀ k j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
        Tail.Fan.NormalData K z → ∀ x ∈ interior K.pts, ∀ y ∈ interior K.pts,
        ∀ h p t : ℝ, p/h ≠ 0 →
          ContDiffAt ℝ ∞ (Y.masksAt S w i * wallError W e A k h p t) (z,x,y) ∧
          |p/h|^(k+1) * ‖iteratedFDeriv ℝ j (Y.masksAt S w i * wallError W e A k h p t) (z,x,y)‖ ≤ M := by
  obtain ⟨d,V,hw,hv,he⟩ := H
  exact supportBox_estimate (i:=Y.A.edge (w i)) (m:=Y.masksAt S w i) hn
    (Y.fine.smooth.support (w (previous i))).isCompact
    (Y.fine.smooth.support (w i)).isCompact hv hw he masksAt_smooth masksAt_support

theorem Shielded.spatial_tip (H : Y.Shielded Z S w i) {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → ∀ x ∈ interior K.pts, ∀ y ∈ interior K.pts,
      ∀ h p t : ℝ, 0 < h → ε ≤ |p| →
        ContDiffAt ℝ ∞ (Y.slotResidual Z S w i h p t) (z,x,y) ∧
        ‖iteratedFDeriv ℝ j (Y.slotResidual Z S w i h p t) (z,x,y)‖ ≤ M*h := by
  obtain ⟨a,A,ha,-,h₀,he⟩ := H.spatial_expansion
  obtain ⟨M,hM,hm⟩ := he 0 j
  let W := Y.slotApertures Z S i
  let e := Y.A.edge (w i)
  refine ⟨M/ε,by positivity,?_⟩
  filter_upwards [hm,ball_mem_nhds (0:space N) ha,siteScene_smooth hn e] with z hz ha' hs
  intro K G x hx y hy h p t hh hp
  have hq := div_ne_zero (abs_pos.mp (hε.trans_le hp)) hh.ne'
  obtain ⟨hf,hb⟩ := hz G x hx y hy h p t hq
  have h' : Y.slotResidual Z S w i h p t =ᶠ[𝓝 (z,x,y)]
      Y.masksAt S w i * wallError W e A 0 h p t := by
    refine guarded_mul (u:=(z,x,y)) (m:=Y.masksAt S w i) (i:=e) (hs x y) ha' (siteScene_inside G hx hy)
      masksAt_support ?_
    intro u hu
    rw [tipResidual_eq (A:=fun _ => vertexLead W e) rfl]
    simp only [wallError,Slab.symbol,Nat.zero_add,Finset.range_one,Finset.sum_singleton,
      pow_zero,one_mul,h₀ u hu]
    rfl
  refine ⟨hf.congr_of_eventuallyEq h',?_⟩
  rw [(h'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  rw [pow_one,abs_div,abs_of_pos hh] at hb
  have hb' := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hh.le)
    (norm_nonneg (iteratedFDeriv ℝ j (Y.masksAt S w i * wallError W e A 0 h p t) (z,x,y)))).trans hb
  field_simp at hb' ⊢
  exact hb'

end Polygon.Transfer.NormalForm.Sectors.Mesh
