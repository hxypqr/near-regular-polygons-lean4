import Polygon.OrbitRouteStrictTolerance
import Polygon.OrbitHexWaveSommerfeldMixedFilter

/-! # Strict sheet estimates on the actual supports of the moving trace -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window CornerPlan
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r η : ℝ} {P : Subdivision hn hR L} {ρ σ : Accuracy P}
    {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {U : Y.Anchors} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image} {i : Fin (S.degree+1)}

def Shielded (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (i : Fin (S.degree+1)) :=
  ∃ (d : ℝ) (V : Bool → Set Rays), elapsed P S i-d < (Y.slotApertures Z S i).lo ∧
    (∀ b, StrictBand (elapsed P S i) d (V b)) ∧
    ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i),
      ∀ b, readings (Y.A.edge (w i)) x y z b ∈ V b

theorem Placed.shielded (hp : Y.Placed r Z σ η U) (ha : RefinesMixed P r ρ σ)
    (ht : StrictTolerance P r ρ) (hs : Y.ShortPair Z η) (hw : w ∈ Y.tipSlots r Z σ η S)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) (U S w))
    (hi : i ∈ (plan (Y.A.edge ∘ w) (elapsed P S) (U S w) hl).strictCuts) :
    Y.Shielded Z S w i := by
  classical
  obtain ⟨_,_,hd,hc,_⟩ := hp S w hw
  obtain ⟨V,hV,hv⟩ := hp.strict ha ht hw hl hi
  have hm := hc.full_support (Finset.mem_filter.mp hw).1
  refine ⟨_,V,(hs.narrow hd.le S w (U S w) i).1,hV,?_⟩
  filter_upwards [hv] with z hz x hx y hy
  exact hz x (hm _ hx) y (hm _ hy)

theorem Shielded.legal (H : Y.Shielded Z S w i) :
    ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i),
      ∀ b, Legal (readings (Y.A.edge (w i)) x y z b).1 := by
  obtain ⟨_,_,_,hV,hv⟩ := H
  filter_upwards [hv] with z hz x hx y hy b
  exact ((hV b).valid _ (hz x hx y hy b)).1

def diffraction (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (z : space N) (h : ℝ) : Pulse S :=
  fun i x y p => (Y.slotApertures Z S i).delayPair
    (readings (Y.A.edge (w i)) x y z) h p (elapsed P S i)

theorem Shielded.diffraction (H : Y.Shielded Z S w i)
    {J : Finset (Fin (S.degree+1))} (hi : i ∉ J) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), x ∈ interior K.pts →
      ∀ y ∈ Y.A.supports (w i), y ∈ interior K.pts → ∀ h p : ℝ,
        |p/h|^j * ‖Y.partialPath Z S (beams (Y.A.edge ∘ w) (elapsed P S) X) J z h l i x y p -
          Y.diffraction Z S w z h i x y p‖ ≤ C := by
  obtain ⟨d,V,hw,hV,hv⟩ := H
  obtain ⟨C,hC,h⟩ := strict_pair hV hw j
  refine ⟨C,hC,?_⟩
  filter_upwards [hv] with z hz
  intro K G x hx hx' y hy hy' u p
  rw [partialPath,Beam.mixed,if_neg hi,Beam.actual,Temporal.bare_eq]
  exact h _ (G.gap (Y.A.edge (w i)))
    _ ((in_sector G _ x).mp (interior_mono (body_sector G _) hx'))
    _ ((in_sector G _ y).mp (interior_mono (body_sector G _) hy'))
    (hz x hx y hy) u p (elapsed P S i)

end Polygon.Transfer.NormalForm.Sectors.Mesh
