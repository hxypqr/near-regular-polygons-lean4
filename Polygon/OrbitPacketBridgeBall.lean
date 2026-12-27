import Polygon.OrbitPacketBridgeJets

/-! # One-sided packet tests with constants uniform in the moving layout -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Coherent Shear.Billiard Shear.Billiard.Angular Metric

set_option maxHeartbeats 1200000 in
theorem Shielded.mobile_ball_jets (H : Y.Shielded Z S w i) (V : Mobile Y Z)
    (m d : ℕ) (F : Coherent.Profile)
    (hf : ContDiff ℝ ∞ F.g) (hg : Function.support F.g ⊆ ball 0 1) (D : ℕ → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
    Tail.Fan.NormalData K z →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ {B h : ℝ} {u : FilterMask}, h ∈ Ioc (0:ℝ) 1 →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) D u →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ c : Plane,
    InteriorPacket K h c → BallJets (F.interiorEnvelope c h (V.G.m z j) u K) d M := by
  choose C hC hc using fun l : Fin (d+1) => H.mobile_envelope_jets V D l.val F hf hg
  let M := ∑ l, C l
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ => hC l
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_all.mpr hc,V.G.smooth_layout Y.fine.smooth] with z hv hsm
  intro K G hx hy B h u hh Hs j hj c hi
  have hb := F.interiorEnvelope_supported (K:=K) (h:=h) c hg (V.G.m z j) u
  have hs := F.envelope_global c hg hf hsm Hs j G hi
  have he := F.interiorEnvelope_eq c hg (V.G.m z j) u hi
  refine ⟨?_,hb,?_⟩
  · rw [he]
    exact Complex.conjCLE.contDiff.comp hs
  intro l hl y hy'
  let k : Fin (d+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  have hk := hv k G B m h u Hs hh hx hy j hj c y (hi y hy')
  rw [he]
  change ‖iteratedFDeriv ℝ l (Complex.conjLIE.toLinearIsometry ∘
    F.envelope c h ((V.G.layout z).m j) u) y‖ ≤ M
  rw [Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
    hs.contDiffAt (show (l:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)]
  exact hk.trans (Finset.single_le_sum (f:=C) (fun l _ => hC l) (Finset.mem_univ k))

variable {b a : ℝ}

set_option maxHeartbeats 1400000 in
theorem Shielded.mobile_initial_bound (H : Y.Shielded Z S w i) (V : Mobile Y Z) (m : ℕ)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (J : ℕ → ℝ) (hb : 0 < b) (ha : b ≤ a) (q : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    ∀ hh : 0 < h, ∀ {K : Body}, Tail.Fan.NormalData K z →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ {B : ℝ} {u : FilterMask},
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) J u →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ {ρ t : ℝ},
    BandCases z K (Y.A.edge (w i)) ρ (h^angleExponent m) t h u (Y.A.supports j) →
    ∀ x ξ : Plane, InteriorPacket K h x →
    InitialBound G h hh x ξ K (V.G.layout z) j u (point (Y.A.edge (w i)+1) z) b a d C q ∨
    (b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*a ∧ Transport z K (ρ/2) (h^angleExponent m) t x ξ) := by
  obtain ⟨r,R',hr,hc⟩ := H.annular
  have hR' : 0 < max a (R'+r) := (hb.trans_le ha).trans_le (le_max_left _ _)
  obtain ⟨d,C,hC,he⟩ := G.tested_rapid (n:=N) hg m (half_pos hr) hR' hb ha (le_max_left _ _) q
  obtain ⟨M,hM,hm⟩ := H.mobile_ball_jets V m d G hf hg J
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), √h < min (r/2) 1 :=
    (Real.continuous_sqrt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto.eventually
      (gt_mem_nhds (by rw [Real.sqrt_zero]; positivity))
  refine ⟨d,C*M,mul_nonneg hC hM,?_⟩
  filter_upwards [((hc.and hm).prod_mk (he.and hu)),
    ((V.G.smooth_layout Y.fine.smooth).and V.G.supported).prod_mk
      (eventually_true (f:=𝓝[>] (0:ℝ)))] with v hv hv'
  rcases v with ⟨z,h⟩
  obtain ⟨⟨hc',hm'⟩,he',hu'⟩ := hv
  obtain ⟨⟨hs,hs'⟩,_⟩ := hv'
  dsimp only
  intro hh K Hn hx hy B u Hu j hj ρ t Hb x ξ hi
  obtain ⟨h₀,h₀'⟩ := lt_min_iff.mp hu'
  have h₁ := hm' Hn hx hy ⟨hh,Real.sqrt_le_one.mp h₀'.le⟩ Hu j hj x hi
  have hB : BandCases z K (Y.A.edge (w i)) ρ (h^angleExponent m) t h u
      ((V.G.layout z).supports j) := by
    intro c l h₁ h₂ x ξ
    exact (Hb c l h₁ h₂ x ξ).imp_left fun h' p hp => h' p (hs' j hp)
  have h₂ := he' hh hs Hu j hB x ξ M hM h₁ (fun hn' => by
    obtain ⟨p,hp,_,_,hd⟩ := G.envelope_active (A:=V.G.layout z) x hg Hu j hn'
    have hp' := hs' j hp
    have hl : dist p (point (Y.A.edge (w i)+1) z) ∈ Icc r R' := by
      rcases hj with rfl|rfl
      · exact hc' p hp' _ hy.choose_spec p (by simp)
      exact hc' _ hx.choose_spec p hp' p (by simp)
    refine ⟨⟨?_,le_trans ?_ (le_max_right a (R'+r))⟩,hi⟩
    · linarith [hl.1,dist_triangle p x (point (Y.A.edge (w i)+1) z)]
    linarith [hl.2,dist_comm p x,dist_triangle x p (point (Y.A.edge (w i)+1) z)])
  refine h₂.imp_left (fun he' κ hk f T hT hf' => ?_)
  rw [mul_right_comm C M T]
  exact he' κ hk f T hT hf'

end Polygon.Transfer.NormalForm.Sectors.Mesh
