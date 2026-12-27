import Polygon.OrbitHexWaveSommerfeldMaskLocal

/-! The L² cost of the two projected actions in the physical word.
All geometry, cutoffs and time labels are those of the moving mesh. -/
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
theorem pinned_bounds (Y : Mesh P) (Z : Slab)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {K : Body} {z : space N},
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
  obtain ⟨B,hB,hb⟩ := pinned_constant Y.A C D
  refine ⟨B,hB,?_⟩
  intro K z H G h hh S w i u hu v M hm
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

