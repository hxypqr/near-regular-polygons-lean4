import Polygon.OrbitHexWaveSommerfeldSlotBare
import Polygon.OrbitHexWaveSommerfeldSlotRegion

/-! Explicit physical kernels for the unequal-time integrals. The
frequency dependence of the complete integrand is smooth and compactly
supported at fixed spatial sites, including on grazing sheets. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {C D : Cutoff}

namespace Mesh
variable (Y : Mesh P)

def slotBare (Z : Slab) (p : space N) (h : ℝ) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (X : SlotSites S) (Q : Fin (S.degree+1) → ℝ) :=
  ∏ i, Temporal.bare (Y.slotApertures Z S i) (Tail.Fan.delta p (Y.A.edge (w i)))
    (centerFrame p (Y.A.edge (w i)) (X (previous i))) (centerFrame p (Y.A.edge (w i)) (X i))
    h ((S.label i).instant P.t) (Q i)

theorem slot_formula (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (z : CycleSpace S.degree) :
    Y.slotField Z C D x h s S w z =
      (univ.pi (fun _ : Fin (S.degree+1) => interior (domain hn hR x h s).pts)).indicator
        (Y.A.spatialWeight w) z.1 * slotFrequency S C D z.2 *
      ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) * Y.slotBare Z (h • s • x) h S w z.1 z.2 := by
  simp only [slotField,Slab.Configuration.density,slotPacket,Slab.normalized,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    slotBare,Temporal.bare_eq,mul_assoc]

lemma slot_bare_smooth {p : space N} {K : Body} (G : Tail.Fan.NormalData K p)
    (Z : Slab) (h : ℝ) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (X : SlotSites S) :
    ContDiff ℝ ∞ (Y.slotBare Z p h S w X) := by
  unfold slotBare
  refine contDiff_prod (fun i _ => ?_)
  exact (Temporal.bare_smooth _ _ _ (G.gap _) _ _).comp (contDiff_apply ℝ ℝ i)

theorem slot_field_regular (Z : Slab) (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ S : Window.Schedule (P.n+1),
      ∀ (w : Y.SlotWord S) (X : SlotSites S),
        ContDiff ℝ ∞ (fun Q => Y.slotField Z C D x h s S w (X,Q)) ∧
        HasCompactSupport (fun Q => Y.slotField Z C D x h s S w (X,Q)) := by
  filter_upwards [Cone.along_arc x (normal_data hn hR)] with h ho s hs S w X
  constructor
  · have hχ : ContDiff ℝ ∞ (slotFrequency S C D) := by
      unfold slotFrequency
      refine contDiff_prod fun i _ => ?_
      have hr : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
      exact hr.comp ((smooth_chi ((S.label i).bandpass_away hc hd)).comp
        (contDiff_apply ℝ ℝ i))
    simp only [slot_formula]
    exact ((contDiff_const.mul hχ).mul contDiff_const).mul
      (Y.slot_bare_smooth (ho s hs) Z h S w X)
  have hk : IsCompact (univ.pi (fun i => tsupport ((S.label i).bandpass C D).band.weight)) :=
    isCompact_univ_pi (fun i => ((S.label i).bandpass C D).band.compact.isCompact)
  refine HasCompactSupport.intro hk ?_
  intro Q hQ
  by_contra he
  exact hQ (fun i _ => subset_tsupport _ (Y.slot_field_support he i).2.2)

end Mesh
end Polygon.Transfer.NormalForm.Sectors

