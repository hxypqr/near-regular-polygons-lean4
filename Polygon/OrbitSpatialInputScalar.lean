import Polygon.OrbitSpatialInitialKernel
import Polygon.OrbitSpatialCoherentEmpty
import Polygon.OrbitWordParamConeJetSingle

/-! # The input side of the strict wall kernel on the actual frequency band -/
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
open scoped ContDiff ComplexConjugate

variable {i : Fin (S.degree+1)} {b a : ℝ}


def InputScalar (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (i : Fin (S.degree+1)) (z : space N) (K : Body)
    (h b a : ℝ) (u : FilterMask) (v : Ambient) (E : ℝ) :=
  ∀ x ∈ Y.A.supports (w (previous i)) ∩ interior K.pts, ∀ p ∈ Icc b a,
    ‖∫ y in interior K.pts, wallKernel (Y.slotApertures Z S i) (Y.A.edge (w i)) z x y h p (elapsed P S i) *
      reject (Y.A.m (w i)) u v y‖ ≤ E

set_option maxHeartbeats 750000 in
theorem Shielded.input_scalar (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (m : ℕ)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (J : ℕ → ℝ) (hb : 0 < b) (ha : b ≤ a) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    ∀ hh : 0 < h, ∀ {K : Body}, Tail.Fan.NormalData K z → NearTable z K →
    Y.A.Valid K (displaced z) P.radius →
    ∀ {B : ℝ} {u : FilterMask}, 0 ≤ B →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) J u →
    ∀ {ρ t : ℝ},
    BandCases z K (Y.A.edge (w i)) ρ (h^angleExponent m) t h u (Y.A.supports (w i)) →
    ∀ c ξ : Plane,
    Y.InputScalar Z S w i z K h b a u ((G.dilate hh).scaled h c ξ)
      (C*h^q*Coherent.weight ξ) ∨
    (b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*a ∧ Transport z K (ρ/2) (h^angleExponent m) t c (-ξ)) := by
  obtain ⟨d,C,hC,he⟩ := H.initial_bound hz m G.reverse (G.reverse_smooth hf) (by rwa [G.reverse_support])
    J hb ha q
  obtain ⟨T,hT,ht⟩ := H.single_symbol hb d
  have hh₀ : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  refine ⟨C*T,mul_nonneg hC hT,?_⟩
  filter_upwards [he,ht.prod_mk hh₀] with v hv hu
  rcases v with ⟨z,h⟩
  dsimp only at hv ⊢
  intro hh K Hn Hv Ha B u hB Hs ρ t Hc c ξ
  by_cases hx : (Y.A.supports (w (previous i)) ∩ interior K.pts).Nonempty
  case neg =>
    left
    intro x hx' p hp
    exact (hx ⟨x,hx'⟩).elim
  by_cases hy : (Y.A.supports (w i) ∩ interior K.pts).Nonempty
  case neg =>
    left
    intro x hx' p hp
    rw [rejected_empty hy,norm_zero]
    exact mul_nonneg (by positivity) (Coherent.weight_nonneg _)
  have h₁ := hv hh Hn Hv Ha hx hy hB Hs (w i) (by simp) Hc c (-ξ)
  rcases h₁ with h₁|h₂
  · left
    intro x hx' p hp
    have hs := hu.1 Hn h p (elapsed P S i) hh hu.2 (hp.1.trans (le_abs_self _))
    have h₃ := h₁.direct Y.fine.smooth Hs hp hT (hs.2 x hx')
    simpa only [Coherent.weight,norm_neg] using h₃
  exact Or.inr (by simpa only [norm_neg] using h₂)

end Polygon.Transfer.NormalForm.Sectors.Mesh
