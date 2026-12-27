import Polygon.OrbitHexWaveSommerfeldSlotLoop

/-! # Exact operator realization before angular truncation, one spatial word at a time -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric


namespace Mesh

variable {Y : Mesh P} {S : Window.Schedule (P.n+1)}

theorem chain_ofFn {α : Type} (f : α → Operators Ambient) (n : ℕ)
    (w : Fin (n+1) → α) :
    chain f f n w = (List.ofFn fun i => f (w i)).prod := by
  induction n with
  | zero => simp [chain,List.ofFn_succ]
  | succ n ih =>
    rw [chain,ih]
    conv_rhs => rw [List.ofFn_succ,List.prod_cons]
    rfl

def slotFactors (Y : Mesh P) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (h s : ℝ) :=
  List.ofFn fun i => Y.slotOp (h • s • x) Z C D h (S.label i,w i)

theorem slotIntegral_eq (Y : Mesh P) (Z : Slab) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ (S : Window.Schedule (P.n+1))
      (w : Y.SlotWord S) {ι : Type} (b : HilbertBasis ι ℂ Ambient),
      Y.slotIntegral Z C D x h s S w = spatialTrace b (Y.slotFactors Z C D x S w h s).prod := by
  filter_upwards [Cone.along_arc x Y.fine.valid,Cone.along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h hv ho hh s hs S w ι b
  have hk := Y.slot_kernels (hv s hs) (ho s hs) hz hc hd hh
  have he := hk.trace hk b (S.enough (by linarith [P.steps])) (labeled S.label w)
  rw [chain_ofFn] at he
  exact he.symm

end Mesh
end Polygon.Transfer.NormalForm.Sectors
