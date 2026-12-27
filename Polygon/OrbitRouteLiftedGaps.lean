import Polygon.OrbitRoutePacketCases
import Polygon.OrbitSpatialCoherentPhases
import Polygon.OrbitHexWaveSommerfeldDirectionsScreen

/-! # The two phase-space cases on every unmarked passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Set Filter Topology OrbitMark OrbitFactor Tail Tail.Fan CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone CutOrder
open Shear.Billiard.Angular
variable {N r : ℕ} [NeZero N] [NeZero r] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {A : Finset (Fin (S.degree+1))}

def LiftedGaps (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = r) (z : space N) (ρ a h : ℝ) (U : Fin r → FilterMask) :=
  ∀ i, let j := atSlot ha i
       let k := atSlot ha (i+1)
       let t := passage ha (elapsed P S) i
       t ∈ Ioo 0 L ∧
        BandCases z (body hn hR z) (Y.A.edge (w j)) ρ a t h (U i) (Y.A.supports (w j)) ∧
        BandCases z (body hn hR z) (Y.A.edge (w k)) ρ a t h (U (i+1))
          (Y.A.supports (w (previous k)))

theorem lifted_gaps (h₅ : 5 ≤ N) {b : ℝ} (hw : w ∈ Y.surviving b Z S)
    (ha : A.card = r) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (x : space N) (m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      let z := h • s • x
      let U := fun i => angleScreen z (Y.A.edge (w (atSlot ha i))) L (h^angleExponent m)
      Y.LiftedGaps S w ha z ρ (h^angleExponent m) h U := by
  obtain ⟨ρ,hρ,hr⟩ := marked_collars hw ha hs
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [along_arc x hr,along_arc x (Shear.Billiard.near_tables h₅ hR),
    Coherent.clearance m (lt_min hρ zero_lt_one),self_mem_nhdsWithin,(eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h hh he hc hp h₁ s hss
  change 0 < h at hp
  have hm : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl : h^angleExponent m ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one hp.le h₁ hm⟩
  have hU (i : Fin r) := angleScreen_spec (h • s • x) (Y.A.edge (w (atSlot ha i))) L hl.1
  dsimp only
  intro i
  have ht := passage_time (P:=P) ha hnn i
  have ht' : passage ha (elapsed P S) i ∈ Icc 0 L := ⟨ht.1.le,ht.2.le⟩
  exact ⟨ht,(hU i).band_cases (he s hss) ht' hρ hl
    (fun p h => hh s hss i p (Or.inr h)) hc,
    (hU (i+1)).band_cases (he s hss) ht' hρ hl
      (fun p h => hh s hss (i+1) p (Or.inl h)) hc⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Profile
open MeasureTheory Set Real Filter Topology OrbitMark Hexagon.Packet.Spectral
open Shear.Billiard.Angular
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n} {u : FilterMask}
    {U : Set Plane} {r t h b d a : ℝ}

theorem band_cases (G : Profile) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (hh : 0 < h) (H : BandCases z K i r a t h u U) (hb : 0 < b) (hbd : b ≤ d)
    (x ξ : Plane) :
    (∀ᵐ p ∂volume, (G.dilate hh).scaled h x ξ p ≠ 0 → p ∈ U → p ∈ K.pts → u.f p ≠ 1 →
      ∀ κ ∈ Icc b d, b*a*(1+‖ξ‖)/(129*(1+d)) ≤
        ‖fderiv ℝ (Shear.Billiard.Angular.phase x ξ (point (i+1) z) (-κ)) p‖) ∨
    (b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*d ∧ Transport z K (r/2) a t x ξ) := by
  rcases H b d hb hbd x ξ with h₁|h₂
  · left
    filter_upwards [((G.dilate hh).wave_mem x ((2*π*h)⁻¹ • ξ)).coeFn_toLp] with p hp hn hu hk hv
    rw [scaled,packet,hp] at hn
    exact h₁ p hu hk hv (G.wave_local _ _ hh hg hn).le
  exact .inr h₂

end Polygon.Transfer.NormalForm.Sectors.Coherent.Profile
