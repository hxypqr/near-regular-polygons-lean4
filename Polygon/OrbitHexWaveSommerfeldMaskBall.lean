import Polygon.OrbitHexWaveSommerfeldMaskInside
import Polygon.OrbitHexWaveSommerfeldMaskLink

/-! Uniform packet bounds in the exact zero-extension convention.
The polygon indicator is included in the packet amplitude. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Profile
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body} {h : ℝ}
    (G : Profile) (c ξ : Plane)

lemma interiorEnvelope_supported (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (f u : FilterMask) :
    tsupport (G.interiorEnvelope c h f u K) ⊆ disk := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  apply Metric.ball_subset_closedBall
  apply hg
  change G.g y ≠ 0
  intro he
  exact hy (by simp [interiorEnvelope,envelope,he])

lemma envelope_global (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (hf : ContDiff ℝ ∞ G.g) (hs : A.Smooth)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    (Hn : Tail.Fan.NormalData K z) (hi : ∀ y ∈ disk, c+√h • y ∈ interior K.pts) :
    ContDiff ℝ ∞ (G.envelope c h (A.m j) u) := by
  refine contDiff_iff_contDiffAt.mpr (fun y => ?_)
  by_cases hy : y ∈ disk
  · exact (G.envelope_smooth c hf hs H j Hn).contDiffAt
      (IsOpen.mem_nhds (isOpen_interior.preimage
        (by fun_prop : Continuous (fun p : Plane => c+√h • p))) (hi y hy))
  apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
    (show y ∈ diskᶜ from hy)] with v hv
  have he : G.g v = 0 := by
    by_contra hn
    exact hv (Metric.ball_subset_closedBall (hg hn))
  simp [envelope,he]

theorem radial_interior (hh : 0 < h) (hs : A.Smooth)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    (K : Body) (q : Plane) (κ : ℝ) (f : Plane → ℂ) :
    (∫ p in interior K.pts, f p * Hexagon.Packet.phase (κ*dist p q/h) *
      reject (A.m j) u ((G.dilate hh).scaled h c ξ) p) =
    (↑(√h) : ℂ) * Hexagon.Packet.phase (⟪ξ,c⟫_ℝ/h) *
      radialIntegral (c-q) ξ (√h) κ
        (fun y => f (c+√h • y) * G.interiorEnvelope c h (A.m j) u K y) := by
  rw [← integral_indicator isOpen_interior.measurableSet]
  simp_rw [Set.indicator_mul_left]
  rw [G.radial_pair c ξ hh hs H j q κ ((interior K.pts).indicator f)]
  congr 2
  funext y
  by_cases hy : c+√h • y ∈ interior K.pts <;> simp [interiorEnvelope,hy]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Profile

namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open Shear.Billiard Shear.Billiard.Angular Metric
open scoped ContDiff
variable {z : space N} {K : Body} {a B h : ℝ} {u : FilterMask}

open Coherent

set_option maxHeartbeats 550000 in
theorem Shielded.ball_jets (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (m d : ℕ) (F : Coherent.Profile)
    (hf : ContDiff ℝ ∞ F.g) (hg : Function.support F.g ⊆ ball 0 1) (D : ℕ → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    ∀ {K : Body}, Tail.Fan.NormalData K z → NearTable z K →
    Y.A.Valid K (displaced z) P.radius →
    (Y.A.supports (w (previous i)) ∩ interior K.pts).Nonempty →
    (Y.A.supports (w i) ∩ interior K.pts).Nonempty →
    ∀ {B : ℝ} {u : FilterMask}, 0 ≤ B →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) D u →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ c : Plane,
      BallJets (F.interiorEnvelope c h (Y.A.m j) u K) d M := by
  obtain ⟨_,_,_,hact⟩ := H.active_disk hz m
  choose C hC hc using fun l : Fin (d+1) => H.envelope_jets D l.val F hf hg
  let M := ∑ l, C l
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ => hC l
  have h₁ : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with h hh hu
    exact ⟨hh,le_of_lt hu⟩
  refine ⟨M,hM,?_⟩
  filter_upwards [hact,(eventually_all.mpr hc).prod_mk h₁] with v ha hv
  rcases v with ⟨z,h⟩
  obtain ⟨hv',hh⟩ := hv
  dsimp only at ha ⊢
  intro K G T V hx hy B u hB Hs j hj c
  have hb := F.interiorEnvelope_supported (K:=K) (h:=h) c hg (Y.A.m j) u
  by_cases hne : F.interiorEnvelope c h (Y.A.m j) u K = 0
  · refine ⟨by rw [hne]; exact contDiff_const,hb,?_⟩
    intro l _ y _
    have he : iteratedFDeriv ℝ l (F.interiorEnvelope c h (Y.A.m j) u K) y = 0 := by
      by_contra hn
      have ht := support_iteratedFDeriv_subset l hn
      simp [hne] at ht
    simpa [he] using hM
  have hi := (ha G T V hx hy hB Hs j hj F hg c hne).2
  have hs := F.envelope_global c hg hf Y.fine.smooth Hs j G hi
  have he := F.interiorEnvelope_eq c hg (Y.A.m j) u hi
  refine ⟨?_,hb,?_⟩
  · rw [he]
    exact Complex.conjCLE.contDiff.comp hs
  intro l hl y hy'
  let k : Fin (d+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  have hk := hv' k G B m h u Hs hh
    (hx.mono inter_subset_left) (hy.mono inter_subset_left) j hj c y (hi y hy')
  rw [he]
  change ‖iteratedFDeriv ℝ l (Complex.conjLIE.toLinearIsometry ∘
    F.envelope c h (Y.A.m j) u) y‖ ≤ M
  rw [Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
    hs.contDiffAt (show (l:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)]
  exact hk.trans (Finset.single_le_sum (f:=C) (fun l _ => hC l) (Finset.mem_univ k))

end Polygon.Transfer.NormalForm.Sectors.Mesh

