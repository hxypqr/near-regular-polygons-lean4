import Polygon.OrbitSpatialSubdivision

/-! # Spatial localization of the exact observed circuit trace -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {k d : ℕ} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}
    {ι : Type} (Y : Mesh P)

namespace Mesh

abbrev Classify (Y : Mesh P) (k d : ℕ) := (Fin (P.n+1) → Fin Y.A.count) → Fin k ⊕ Fin d

def value (b : HilbertBasis ι ℂ Ambient) (C D : Cutoff) (x : space N)
    (h s : ℝ) (w : Fin (P.n+1) → Fin Y.A.count) :=
  spatialTrace b (Y.A.product C D (h • s • x) Y.W h P.t P.n w)

def block (b : HilbertBasis ι ℂ Ambient) (C D : Cutoff) (x : space N)
    (c : Y.Classify k d) (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ w ∈ paths Y.A.m P.t P.n with c w = i, Y.value b C D x h s w

theorem split (b : HilbertBasis ι ℂ Ambient) (C D : Cutoff) (x : space N)
    (c : Y.Classify k d) (h s : ℝ) :
    ∑ w ∈ paths Y.A.m P.t P.n, Y.value b C D x h s w =
      (∑ i, Y.block b C D x c (.inl i) h s) + ∑ j, Y.block b C D x c (.inr j) h s := by
  have he := Finset.sum_fiberwise (paths Y.A.m P.t P.n) c (Y.value b C D x h s)
  rw [Fintype.sum_sum_type] at he
  exact he.symm

variable {r : ℕ} [NeZero r]

theorem rapid_split (B : CircuitFamily N r k) {P : Subdivision hn hR B.L}
    (Y : Mesh P) (b : HilbertBasis ι ℂ Ambient) (hc : Away C)
    (H : Surrounds D (adjusted B hc)) (x : space N)
    (c : Y.Classify k d) (q : ℝ) :
    Rate q (fun h s => B.unscaled C hn hR h (s • x) -
      ((∑ i, Y.block b (adjusted B hc) D x c (.inl i) h s) +
       ∑ j, Y.block b (adjusted B hc) D x c (.inr j) h s)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt q
  obtain ⟨_,_,he⟩ := Y.confined.trace Y.fine (adjusted_away B hc) H x P.steps P.duration
  obtain ⟨M,hM⟩ := he k
  apply Rate.lower _ hk.le
  refine ⟨M,?_⟩
  filter_upwards [hM] with h hh s hs
  rw [observed B hn hR hc,← Y.split b (adjusted B hc) D x c,Real.rpow_natCast]
  exact (hh s hs).2 ι b

end Mesh
end Polygon.Transfer.NormalForm.Sectors
