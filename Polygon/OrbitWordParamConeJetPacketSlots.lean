import Polygon.OrbitWordParamConeJetPacketCommute

/-! # Either ordered kernel slot, paired with the true even gate and odd packet -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}

open Coherent Coherent.Moving Wall Tail SchwartzMap
variable {B : Set 𝓢(Plane,ℂ)} {b : ℝ}

set_option maxHeartbeats 900000 in
theorem Shielded.gate_pair (H : Y.Shielded Z S w i) (G : EvenFamily hn hR Y.A)
    (hs : Bornology.IsVonNBounded ℂ B) (hb : 0 < b) (m d k : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body} {V : Region},
    Tail.Fan.NormalData K z → V.pts = K.pts →
    ∀ h κ t : ℝ, ∀ hh : h ∈ Ioc (0:ℝ) 1, b ≤ |κ| →
    ∀ r : ℝ, 3*(h^reserve m*h^angleExponent m) < r → 4*r ≤ G.radius →
    ∀ (x ξ : Plane) (e : Bool) (l : Option (Fin N)) (C : ℝ),
    let W := Y.slotApertures Z S i
    let j := Y.A.edge (w i)
    InChart z K j e x r l →
    EndTest m d k C h x ξ (point (j+1) z) κ →
    ∀ g ∈ B,
    let v := fold V z l (trimPacket g m hh.1 x ξ)
    (∀ y ∈ Y.A.supports (w i) ∩ interior K.pts,
      ‖∫ p in interior K.pts, wallKernel W j z p y h κ t *
        (G.m z (w (previous i))).multiplier v p‖ ≤ C*T) ∧
    (∀ y ∈ Y.A.supports (w (previous i)) ∩ interior K.pts,
      ‖∫ p in interior K.pts, wallKernel W j z y p h κ t *
        (G.m z (w i)).multiplier v p‖ ≤ C*T) := by
  obtain ⟨L',hL,hf⟩ := H.folded_symbol hb d
  obtain ⟨A,hA,he⟩ := G.gates Y.fine.smooth
  obtain ⟨M,hM,hm⟩ := GateMask.family_jets hA hs d k
  refine ⟨L'*M,mul_nonneg hL hM,?_⟩
  filter_upwards [hf,he,G.support,G.even] with z hz ha hsupport heven
  intro K V Hn hV h κ t hh hκ r hr hr' x ξ e l C W j hc ht g hg v
  have hgate (a : Fin Y.A.count) := ha a
  have support (a : Fin Y.A.count) (D : GateMask A) (hD : D.filter = G.m z a) :
      tsupport D.filter.f ⊆ interior (Y.A.supports a) := by
    rw [hD]
    exact (hsupport a).trans (support_interior (Y.fine.smooth.smooth a).continuous)
  have even (a : Fin Y.A.count) (D : GateMask A) (hD : D.filter = G.m z a) :
      ∀ u, dist u (mirror z j e u) < 4*r → D.filter.f (mirror z j e u) = D.filter.f u := by
    rw [hD]
    exact fun u hu => heven (Wall.side j e) u (hu.le.trans hr') a
  have h₀ := hz Hn h κ t hh.1 hh.2 hκ e e
  rw [←mul_assoc C]
  constructor
  · intro y hy
    obtain ⟨D,hD⟩ := hgate (w (previous i))
    unfold v
    rw [← hD,D.trim_commute hh hr hc (even _ D hD)]
    exact ht.gate (F:=fun p => full W z j e e p y h κ t)
      (P:=fun p => wallKernel W j z p y h κ t) hh hr hV hc
      (support _ D hD) (even _ D hD) hM (hm D hh x g hg m) hL (h₀.1 y hy)
      (fun _ hp => full_eq Hn hp hy.2 _ _ _ _ _ _ _) (fun _ => full_left Hn _ _ _ _ _ _ _ _ _)
  intro y hy
  obtain ⟨D,hD⟩ := hgate (w i)
  unfold v
  rw [← hD,D.trim_commute hh hr hc (even _ D hD)]
  exact ht.gate (F:=fun p => full W z j e e y p h κ t)
    (P:=fun p => wallKernel W j z y p h κ t) hh hr hV hc
    (support _ D hD) (even _ D hD) hM (hm D hh x g hg m) hL (h₀.2 y hy)
    (fun _ hp => full_eq Hn hy.2 hp _ _ _ _ _ _ _) (fun _ => full_right Hn _ _ _ _ _ _ _ _ _)

end Polygon.Transfer.NormalForm.Sectors.Mesh
