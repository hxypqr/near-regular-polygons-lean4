import Polygon.OrbitPacketBridgeInterior

/-! # Uniform bounds for the two marked physical actions

The normalization for the original supports also works on all the
moving layouts, by monotonicity of the output support volumes. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}
open CutOrder Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
open Coherent

open scoped ComplexConjugate
open ContinuousLinearMap

set_option maxHeartbeats 600000 in
theorem pinned_bounds_of_supports (Y₀ : Mesh P) (Z : Slab)
    (hc : Away C) (hd : Away D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Y : Mesh P), Confined Y.A P.radius (P.t+P.t) Z →
    (∀ j, ∃ j₀, Y.A.supports j ⊆ Y₀.A.supports j₀) →
    ∀ {K : Body} {z : space N},
    Y.A.Valid K (displaced z) P.radius → Tail.Fan.NormalData K z →
    ∀ {h : ℝ}, 0 < h → ∀ (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) {u : FilterMask}, (∀ x, ∃ a : ℝ, u.f x = ↑a) →
    ∀ (v : Ambient) {M : ℝ}, 0 ≤ M →
    let W := Y.slotApertures Z S i
    let e := Y.A.edge (w i)
    let t := elapsed P S i
    let F := Y.gates S w
    let L := Y.passes Z hc hd K h S
    ((∀ x ∈ Y.A.supports (w (previous i)) ∩ interior K.pts,
       ∀ p : ℝ, ((S.label i).bandpass C D).chi 3 p ≠ 0 →
         ‖∫ y in interior K.pts, wallKernel W e z x y h p t * reject (F i) u v y‖ ≤ M) →
       ‖(Y.barriers S w (previous i) * L i * reject (F i) u) v‖ ≤ B / h * M) ∧
    ((∀ y ∈ Y.A.supports (w i) ∩ interior K.pts,
       ∀ p : ℝ, ((S.label i).bandpass C D).chi 3 p ≠ 0 →
         ‖∫ x in interior K.pts, conj (wallKernel W e z x y h p t) *
            reject (F (previous i)) u v x‖ ≤ M) →
       ‖adjoint (reject (F (previous i)) u * CutOrder.front F L i) v‖ ≤ B / h * M) := by
  obtain ⟨B,hB,hb₀⟩ := pinned_constant Y₀.A C D
  refine ⟨B,hB,?_⟩
  intro Y hz hsup K z H G h hh S w i u hu v M hm
  have hb (j : Fin Y.A.count) (l : TimeSlot) :
      √(volume.real (Y.A.supports j)) * chiCost (l.bandpass C D) ≤ B := by
    obtain ⟨j₀,hj⟩ := hsup j
    have hs₀ : IsCompact (Y₀.A.supports j₀) := Y₀.fine.smooth.support j₀
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (measureReal_mono hj
      hs₀.measure_lt_top.ne)) (chiCost_nonneg _)).trans (hb₀ j₀ l)
  let e := Y.A.edge (w i)
  let f := Y.A.m (w i)
  let L := Y.passes Z hc hd K h S i
  have hf : Measurable (centerFrame z e) := (frame_smooth z e).continuous.measurable
  have he : Y.slotOp z Z C D h (S.label i,w i) = L * f.multiplier := by
    unfold L f passes
    rw [TimeSlot.wave_eq]
    exact H.window G (Y.slot_confined hz (S.label i)).short
      ((S.label i).bandpass_away hc hd) hh _ _
  have hp : ∃ J, L*f.multiplier = padded K J := by
    unfold L passes
    rw [TimeSlot.wave_eq]
    exact ⟨_,padded_cut _ _ _⟩
  obtain ⟨hk,ha⟩ := Y.slot_kernels H G hz hc hd hh (S.label i,w i)
  rw [he] at ha
  unfold slotKernel Layout.kernel at ha hk
  dsimp only at ha hk ⊢
  constructor
  · intro h₁
    exact ha.pinned_bound_left hp Y.fine.smooth hh (G.gap e) hf
      (hb (w (previous i)) (S.label i)) v hm h₁
  intro h₂
  exact ha.pinned_bound_right (i:=w (previous i)) hk hp Y.fine.smooth hh (G.gap e)
    hf (hb (w i) (S.label i)) hu v hm h₂

end Polygon.Transfer.NormalForm.Sectors.Mesh
