import Polygon.OrbitWordParamConeJetSection
import Polygon.OrbitSpatialCoherentTested

/-! # Two single-endpoint symbol estimates for a shielded spatial slot -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}


theorem Shielded.single_symbol (H : Y.Shielded Z S w i) {b : ℝ} (hb : 0 < b) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ h κ t : ℝ, 0 < h → h ≤ 1 → b ≤ |κ| →
      let W := Y.slotApertures Z S i
      let e := Y.A.edge (w i)
      let X := Y.A.supports (w (previous i)) ∩ interior K.pts
      let B := Y.A.supports (w i) ∩ interior K.pts
      (∀ y ∈ B, Coherent.SymbolAt (fun x => (phase (κ*dist x (point (e+1) z)/h))⁻¹ *
        wallKernel W e z x y h κ t) d M X) ∧
      (∀ x ∈ X, Coherent.SymbolAt (fun y => (phase (κ*dist y (point (e+1) z)/h))⁻¹ *
        wallKernel W e z x y h κ t) d M B) := by
  obtain ⟨δ,V,hw,hv,he⟩ := H
  have hall (a : Fin (d+1)) := supportBox_amplitude (i:=Y.A.edge (w i)) hn
    (Y.fine.smooth.support (w (previous i))).isCompact
    (Y.fine.smooth.support (w i)).isCompact hv hw he hb a.val
  choose M hM hm using hall
  refine ⟨∑ a, M a, Finset.sum_nonneg (fun a _ => hM a),?_⟩
  filter_upwards [eventually_all.mpr hm] with z hz K G h κ t hh hu hk
  intro W e X B
  have bound (x : Plane) (hx : x ∈ X) (y : Plane) (hy : y ∈ B) (a : Fin (d+1)) :=
    let h' := hz a G x hx y hy h κ t hh hu hk
    radial_sections h'.1 (h'.2.trans
      (Finset.single_le_sum (f:=M) (fun j _ => hM j) (Finset.mem_univ a)))
  constructor
  · intro y hy x hx
    exact ⟨(bound x hx y hy 0).1.1,fun j hj => (bound x hx y hy ⟨j,by omega⟩).1.2⟩
  intro x hx y hy
  exact ⟨(bound x hx y hy 0).2.1,fun j hj => (bound x hx y hy ⟨j,by omega⟩).2.2⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
