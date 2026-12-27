import Polygon.OrbitHexWaveSommerfeldDirectionsScreen

/-! The actual two supports at each shielded passage already give the radial
margins for differentiating angular masks. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Shear.Billiard.Angular

lemma Shielded.annular (H : Y.Shielded Z S w i) :
    ∃ r R : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 (0:space N),
    ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i),
    ∀ p ∈ ({x,y} : Set Plane), dist p (point (Y.A.edge (w i)+1) z) ∈ Icc r R := by
  obtain ⟨U,hU,hl,hv⟩ := H.compact_visits
  obtain ⟨r,hr,h₀⟩ := compact_radii hU (fun u hu => (hl u hu).2)
  obtain ⟨B,hB⟩ := hU.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨r,B,hr,?_⟩
  filter_upwards [hv] with z hz x hx y hy
  let e := Y.A.edge (w i)
  have hb := hB _ (hz x hx y hy false)
  change ‖(‖centerFrame z e x‖,‖centerFrame z e y‖)‖ ≤ B at hb
  rw [Prod.norm_def,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _)] at hb
  have he := h₀ _ (hz x hx y hy false)
  intro p hp
  rw [← point_lens]
  rcases hp with rfl|rfl
  · exact ⟨he.1,(le_max_left ..).trans hb⟩
  exact ⟨he.2,(le_max_right ..).trans hb⟩

theorem Shielded.screen_jets (H : Y.Shielded Z S w i) (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
    ∀ B a : ℝ, ∀ u : FilterMask, Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B a D u →
    a ∈ Ioc (0:ℝ) 1 →
    ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i),
    ∀ p ∈ ({x,y} : Set Plane), p ∈ interior K.pts →
      ContDiffAt ℝ ∞ u.f p ∧ ‖iteratedFDeriv ℝ k u.f p‖ ≤ C*(a⁻¹)^k ∧
        ‖iteratedFDeriv ℝ k (fun q => 1-u.f q) p‖ ≤ C*(a⁻¹)^k := by
  obtain ⟨r,R,hr,hv⟩ := H.annular
  obtain ⟨C,hC,hc⟩ := Shear.Billiard.Angular.Screen.jets (n:=N) hr R D k
  refine ⟨C,hC,?_⟩
  filter_upwards [hv] with z hz
  intro K G B a u hu ha x hx y hy p hp hp'
  let e := Y.A.edge (w i)
  have hg := (in_sector G e p).mp (interior_mono (body_sector G e) hp')
  have he := hz x hx y hy p hp
  exact ⟨hu.smooth (G.gap e) hg,hc z e B a u hu ha p _ (G.gap e) hg he.1 he.2⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

