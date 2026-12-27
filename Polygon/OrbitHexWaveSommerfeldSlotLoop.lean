import Polygon.OrbitHexWaveSommerfeldSlotKernel
import Polygon.OrbitSpatialMerged

/-! Exact exterior-mask expansion of the scheduled trace. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {K : Body} {C D : Cutoff} {p : space N}
    {Z : Slab} {h : ℝ} {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {ι : Type}

namespace Mesh

variable (Y : Mesh P)

abbrev SlotWord (S : Window.Schedule (P.n+1)) :=
  Fin (S.degree+1) → Fin Y.A.count

def slotIntegral (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  let J := Y.slotKernel (domain hn hR x h s) (h • s • x) Z C D h
  loop J J S.degree (labeled S.label w)

def slotWeight (r : ℝ) {S : Window.Schedule (P.n+1)} (w : Y.SlotWord S) :=
  ∏ i, Y.farMask r (w i)

theorem slot_trace (b : HilbertBasis ι ℂ Ambient)
    (H : Y.A.Valid K (displaced p) P.radius) (G : Tail.Fan.NormalData K p)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) (hh : 0 < h)
    (r : ℝ) (S : Window.Schedule (P.n+1)) :
    spatialTrace b (propagate (doubleSteps Y.W Z hc hd P.t) (Y.exteriorMult r) S.cuts K h) =
      ∑ w : Y.SlotWord S, Y.slotWeight r (S:=S) w *
        loop (Y.slotKernel K p Z C D h) (Y.slotKernel K p Z C D h) S.degree (labeled S.label w) := by
  have he := labeled_trace (Y.slot_kernels H G hz hc hd hh) b (Y.farMask r)
    (S.enough (by linarith [P.steps])) S.label
  simp_rw [Y.slot_sum H G hz hc hd hh r] at he
  rw [S.propagate_eq]
  exact he

def expanded (r : ℝ) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w : Y.SlotWord (F E), Y.slotWeight r (S:=F E) w * Y.slotIntegral Z C D x h s (F E) w

theorem merged_expansion (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      Y.merged b r F Z hc hd x h s = Y.expanded r F Z C D x h s := by
  filter_upwards [Cone.along_arc x Y.fine.valid,Cone.along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h hv ho hh s hs
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun E _ => ?_
  exact congrArg ((-1:ℂ)^(S \ E).card * ·)
    (Y.slot_trace b (hv s hs) (ho s hs) hz hc hd hh r (F E))

end Mesh
end Polygon.Transfer.NormalForm.Sectors

