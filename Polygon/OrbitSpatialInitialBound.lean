import Polygon.OrbitSpatialCoherentTested
import Polygon.OrbitRouteLiftedGaps

/-! # Uniform one-sided rapid alternative at an actual marked passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff

variable {i : Fin (S.degree+1)} {b a : ℝ}

def InitialBound (G : Coherent.Profile) (h : ℝ) (hh : 0 < h)
    (x ξ : Plane) (K : Body) (A : Layout N) (j : Fin A.count) (u : FilterMask)
    (y : Plane) (b a : ℝ) (d : ℕ) (C q : ℝ) :=
  ∀ κ ∈ Icc b a, ∀ (f : Plane → ℂ) (T : ℝ), 0 ≤ T →
    SymbolAt f d T (A.supports j ∩ interior K.pts) →
    ‖G.tested h hh x ξ K (A.m j) u y κ f‖ ≤ C*T*h^q*Coherent.weight ξ

set_option maxHeartbeats 600000 in
theorem Shielded.initial_bound (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (m : ℕ)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (J : ℕ → ℝ) (hb : 0 < b) (ha : b ≤ a) (q : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    ∀ hh : 0 < h, ∀ {K : Body}, Tail.Fan.NormalData K z → NearTable z K →
    Y.A.Valid K (displaced z) P.radius →
    (Y.A.supports (w (previous i)) ∩ interior K.pts).Nonempty →
    (Y.A.supports (w i) ∩ interior K.pts).Nonempty →
    ∀ {B : ℝ} {u : FilterMask}, 0 ≤ B →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) J u →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ {ρ t : ℝ},
    BandCases z K (Y.A.edge (w i)) ρ (h^angleExponent m) t h u (Y.A.supports j) →
    ∀ x ξ : Plane,
    InitialBound G h hh x ξ K Y.A j u (point (Y.A.edge (w i)+1) z) b a d C q ∨
    (b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*a ∧ Transport z K (ρ/2) (h^angleExponent m) t x ξ) := by
  obtain ⟨r,R',hr,hc⟩ := H.active_disk hz m
  have hR' : 0 < max a R' := (hb.trans_le ha).trans_le (le_max_left _ _)
  obtain ⟨d,C,hC,he⟩ := G.tested_rapid (n:=N) hg m hr hR' hb ha (le_max_left _ _) q
  obtain ⟨M,hM,hm⟩ := H.ball_jets hz m d G hf hg J
  refine ⟨d,C*M,mul_nonneg hC hM,?_⟩
  filter_upwards [hc,hm,Filter.Eventually.prod_mk (eventually_true (f:=𝓝 (0:space N))) he]
    with v hv hv' hs
  rcases v with ⟨z,h⟩
  dsimp only at hv hv' ⊢
  intro hh K Hn Ht Ha hx hy B u hB Hu j hj ρ t Hb x ξ
  have ht := hv Hn Ht Ha hx hy hB Hu j hj G hg x
  have h₁ := hv' Hn Ht Ha hx hy hB Hu j hj x
  have h₂ := hs.2 hh Y.fine.smooth Hu j Hb x ξ M hM h₁ (fun hn' => by
    obtain ⟨⟨hl,hu⟩,hi⟩ := ht hn'
    exact ⟨⟨hl,hu.trans (le_max_right _ _)⟩,hi⟩)
  refine h₂.imp_left (fun he' κ hk f T hT hf' => ?_)
  rw [mul_right_comm C M T]
  exact he' κ hk f T hT hf'

end Polygon.Transfer.NormalForm.Sectors.Mesh
