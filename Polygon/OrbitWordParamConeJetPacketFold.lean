import Polygon.OrbitWordParamConeJetPacketWall

/-! # Uniform endpoint estimates on both sides of the reflecting wall -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}


open Wall

lemma support_interior {f : Plane → ℂ} (hf : Continuous f) :
    Function.support f ⊆ interior (tsupport f) := by
  exact interior_maximal (subset_tsupport _) (isOpen_ne_fun hf continuous_const)

theorem Shielded.folded_symbol (H : Y.Shielded Z S w i) {b : ℝ} (hb : 0 < b) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ h κ t : ℝ, 0 < h → h ≤ 1 → b ≤ |κ| → ∀ e f : Bool,
      let W := Y.slotApertures Z S i
      let j := Y.A.edge (w i)
      let X := Y.A.supports (w (previous i))
      let B := Y.A.supports (w i)
      (∀ y ∈ B ∩ interior K.pts, Coherent.SymbolAt (strippedLeft W z j e f h κ t y)
        d M (foldedSupport z j e K (interior X))) ∧
      (∀ x ∈ X ∩ interior K.pts, Coherent.SymbolAt (strippedRight W z j e f h κ t x)
        d M (foldedSupport z j f K (interior B))) := by
  obtain ⟨M,hM,hm⟩ := H.single_symbol hb d
  obtain ⟨δ,V,hw,hv,he⟩ := H
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,he] with z hz hu K G h κ t hh h₁ hk e f
  intro W j X B
  obtain ⟨hl,hr⟩ := hz G h κ t hh h₁ hk
  have hq : κ/h ≠ 0 := div_ne_zero (abs_pos.mp (hb.trans_le hk)) hh.ne'
  constructor
  · intro y hy
    refine Coherent.SymbolAt.odd ?_ (mirror z j e) (fun x => (stripped_odd G W j e f h κ t x y).1)
    apply (hl y hy).closed_side isOpen_interior interior_subset
    · intro x hx
      rw [strippedLeft,full_eq G hx hy.2]
    intro x hx
    exact (stripped_smooth (amp_smooth G hx.2 (interior_subset hy.2) hv hw
      (hu x (interior_subset hx.1) y hy.1) hq t e f)).1
  intro x hx
  refine Coherent.SymbolAt.odd ?_ (mirror z j f) (fun y => (stripped_odd G W j e f h κ t x y).2)
  apply (hr x hx).closed_side isOpen_interior interior_subset
  · intro y hy
    rw [strippedRight,full_eq G hx.2 hy]
  intro y hy
  exact (stripped_smooth (amp_smooth G (interior_subset hx.2) hy.2 hv hw
    (hu x hx.1 y (interior_subset hy.1)) hq t e f)).2

end Polygon.Transfer.NormalForm.Sectors.Mesh
