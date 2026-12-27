import Polygon.OrbitWordParamConeJetPacketReach
import Polygon.OrbitWordParamConeJetPacketEnd

/-! # The folded physical packet at both ends of a shielded slot -/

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

def GatePair (Y : Mesh P) (G : EvenFamily hn hR Y.A) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (i : Fin (S.degree+1)) (z : space N) (K : Body)
    (h κ t : ℝ) (v : Ambient) (T : ℝ) : Prop :=
  let W := Y.slotApertures Z S i
  let j := Y.A.edge (w i)
  (∀ y ∈ Y.A.supports (w i) ∩ interior K.pts,
    ‖∫ p in interior K.pts, wallKernel W j z p y h κ t *
      (G.m z (w (previous i))).multiplier v p‖ ≤ T) ∧
  (∀ y ∈ Y.A.supports (w (previous i)) ∩ interior K.pts,
    ‖∫ p in interior K.pts, wallKernel W j z y p h κ t *
      (G.m z (w i)).multiplier v p‖ ≤ T)

open Transfer.Ray Shear.Billiard.Angular

set_option maxHeartbeats 900000 in
theorem Shielded.trimmed_pair (H : Y.Shielded Z S w i)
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
      (fold V z l (trimPacket g m hh x ξ)) (T*h^q) := by
  obtain ⟨a,A,α,ha,hα,he⟩ := H.reach hz
  obtain ⟨d,k,C,hC,ht⟩ := separated_test m hc ha (max A D) q
  obtain ⟨T,hT,hp⟩ := H.gate_pair G hs hb m d k
  refine ⟨C*T,α,by positivity,hα,_,inter_mem ht
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)),?_⟩
  filter_upwards [hp,he,G.support] with z hp' hv hsupport
  intro h hh'
  obtain ⟨hg,hu⟩ := hh'
  change h < 1 at hu
  intro K V Hn Hk hA hV hh κ t hκ r hr hr' hrα x ξ l hf hξ g hg'
  let v := fold V z l (trimPacket g m hh x ξ)
  let W := Y.slotApertures Z S i
  let j := Y.A.edge (w i)
  have active (a : Fin Y.A.count) (f : Plane → ℂ)
      (hn : (∫ p in interior K.pts, f p * (G.m z a).multiplier v p) ≠ 0) :
      ∃ p ∈ Y.A.supports a ∩ interior K.pts, dist p x < 5*r := by
    obtain ⟨p,⟨h₁,h₂⟩,h₃⟩ := active_point (g:=g) (ξ:=ξ) (V:=V)
      (D:=G.m z a) (f:=f) hh hr hf hn
    exact ⟨p,⟨subset_tsupport _ (hsupport a (subset_tsupport _ h₁)),h₂⟩,h₃⟩
  have bound (u : Plane) (hu' : u ∈ Y.A.supports (w (previous i)) ∩ interior K.pts)
      (v' : Plane) (hv' : v' ∈ Y.A.supports (w i) ∩ interior K.pts)
      (p : Plane) (hp : p ∈ ({u,v'} : Set Plane)) (hx : dist p x < 5*r) :
      Y.GatePair G Z S w i z K h κ t v (C*T*h^q) := by
    obtain ⟨ho,e,hf'⟩ := hv Hn Hk hA hrα hf u hu' v' hv' p hp hx
    have test := hg x ξ (point (j+1) z) κ ⟨ho.1,ho.2.trans (le_max_left _ _)⟩
      (hκ.2.trans (le_max_right _ _)) (hξ (dist_pos.mp (ha.trans_le ho.1)))
    rw [mul_right_comm C]
    exact hp' Hn hV h κ t ⟨hh,hu.le⟩ hκ.1 r hr hr' x ξ e l (C*h^q) hf' test g hg'
  constructor
  · intro y hy
    by_cases h₀ : (∫ p in interior K.pts, wallKernel W j z p y h κ t *
        (G.m z (w (previous i))).multiplier v p) = 0
    · exact (congrArg norm h₀).trans_le (by rw [norm_zero]; positivity)
    obtain ⟨p,pp,hx⟩ := active (w (previous i)) (fun p => wallKernel W j z p y h κ t) h₀
    exact (bound p pp y hy p (by simp) hx).1 y hy
  intro y hy
  by_cases h₀ : (∫ p in interior K.pts, wallKernel W j z y p h κ t *
      (G.m z (w i)).multiplier v p) = 0
  · exact (congrArg norm h₀).trans_le (by rw [norm_zero]; positivity)
  obtain ⟨p,pp,hx⟩ := active (w i) (fun p => wallKernel W j z y p h κ t) h₀
  exact (bound y hy p pp p (by simp) hx).2 y hy

end Polygon.Transfer.NormalForm.Sectors.Mesh
