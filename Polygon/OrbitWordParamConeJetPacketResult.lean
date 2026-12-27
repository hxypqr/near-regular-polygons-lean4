import Polygon.OrbitWordParamConeJetPacketPhysical
import Polygon.OrbitWordParamConeJetPacketMasked

/-! # Rapid terminal decay of genuine untruncated packets at moving even gates -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}


open Coherent Coherent.Moving Wall Tail SchwartzMap Shear.Billiard
variable {B : Set 𝓢(Plane,ℂ)} {b : ℝ}

open Transfer.Ray Shear.Billiard.Angular

set_option maxHeartbeats 900000 in
theorem Shielded.physical_pair (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (G : EvenFamily hn hR Y.A)
    (hs : Bornology.IsVonNBounded ℂ B) (hb : 0 < b) {c : ℝ} (hc : 0 < c)
    (m : ℕ) (D q : ℝ) :
    ∃ T α : ℝ, 0 ≤ T ∧ 0 < α ∧
    ∃ U ∈ 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (0:space N), ∀ h ∈ U, ∀ {K : Body} {V : Region},
    Tail.Fan.NormalData K z → Arena z K → Y.A.Valid K (displaced z) P.radius →
    V.pts = K.pts → ∀ hh : 0 < h, ∀ κ t : ℝ, |κ| ∈ Icc b D →
    ∀ r : ℝ, 3*(h^reserve m*h^angleExponent m) < r → 4*r ≤ G.radius → r < α →
    ∀ (x ξ : Plane) (l : Option (Fin N)), diskChart z K x r l →
    (x ≠ point (Y.A.edge (w i)+1) z →
      c * h^angleExponent m * (1+‖ξ‖) ≤ ‖ξ + κ • unitDir (x-point (Y.A.edge (w i)+1) z)‖) →
    ∀ g ∈ B, Y.GatePair G Z S w i z K h κ t
      (fold V z l (Moving.packet g hh x ξ)) (T*h^q) := by
  obtain ⟨T,α,hT,hα,U,hU,he⟩ := H.trimmed_pair hz G hs hb hc m D q
  obtain ⟨C,hC,ht⟩ := folded_tail (n:=N) hs m q
  obtain ⟨M,hM,hm⟩ := H.single_symbol hb 0
  refine ⟨T+M*C,α,by positivity,hα,_,inter_mem hU
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)),?_⟩
  filter_upwards [he,hm,G.support] with z hf hv hsupport
  intro h hh'
  obtain ⟨h₀,hu⟩ := hh'
  change h < 1 at hu
  intro K V Hn Hk hA hV hh κ t hκ r hr hr' hrα x ξ l hf' hξ g hg
  have hp := hf h h₀ Hn Hk hA hV hh κ t hκ r hr hr' hrα x ξ l hf' hξ g hg
  obtain ⟨hw,hd,hb'⟩ := ht g hg h ⟨hh,hu.le⟩ hh x ξ V z l
  obtain ⟨hy,hx⟩ := hv Hn h κ t hh hu.le hκ.1
  have support (a : Fin Y.A.count) : Function.support (G.m z a).f ⊆ Y.A.supports a :=
    fun _ h => subset_tsupport _ (hsupport a (subset_tsupport _ h))
  have meas (a : Fin Y.A.count) : MeasurableSet (Y.A.supports a) :=
    (isClosed_tsupport _).measurableSet
  have mask (a : Fin Y.A.count) : ∀ᵐ p ∂volume, ‖(G.m z a).f p‖ ≤ 1 :=
    (G.m z a).bounded
  let W := Y.slotApertures Z S i
  let j := Y.A.edge (w i)
  rw [add_mul,mul_assoc M]
  constructor
  · intro y hy'
    refine (masked_loss (d:=0) (o:=point (j+1) z) (κ:=κ) (h:=h)
      (f:=fun p => wallKernel W j z p y h κ t) hw hd hb' (mask (w (previous i))) (support _) (meas _)
      isOpen_interior.measurableSet hM ?_).trans (add_le_add (hp.1 y hy') le_rfl)
    exact hy y hy'
  intro y hy'
  refine (masked_loss (d:=0) (o:=point (j+1) z) (κ:=κ) (h:=h)
    (f:=fun p => wallKernel W j z y p h κ t) hw hd hb' (mask (w i)) (support _) (meas _)
    isOpen_interior.measurableSet hM ?_).trans (add_le_add (hp.2 y hy') le_rfl)
  exact hx y hy'

end Polygon.Transfer.NormalForm.Sectors.Mesh
