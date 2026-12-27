import Polygon.OrbitSpatialSparse
import Polygon.OrbitWordParamConeReduction

/-! # From estimates of spatial products to the trace of a circuit family

Each summand is an iterated scalar integral of the actual sector kernels.
The spatial series omits inaccessible paths and off-front words.
The functions on the comparison side are sampled physical kernels. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {m k d : ℕ} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}
    {B : CircuitFamily N (m+1) k} {P : Subdivision hn hR B.L}

theorem Mesh.compare (Y : Mesh P)
    (H : Surrounds D (adjusted B hc)) (h₅ : 5 ≤ N) (hi : ∀ i, inward (B.circuits i))
    (x : space N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : ∀ i, Cone.Sampling (B.circuits i) C x ρ,
      ∀ {d : ℕ} (c : Y.Classify k d),
      (∀ i, ∃ F : LocalDensity, (A i).Tests B.L F ∧
        Remainder (m+1) hn hR (adjusted B hc) x
          (fun h s => Y.localized (adjusted B hc) D x c (.inl i) h s - average B.L (F h s))) →
      (∀ j, Remainder (m+1) hn hR (adjusted B hc) x (Y.localized (adjusted B hc) D x c (.inr j))) →
      Rate (((m:ℝ)+1)/2-3/4)
        (fun h s => B.unscaled C hn hR h (s • x) -
          h^(((m:ℝ)+1)/2-1) • B.geometric C h (s • x)) := by
  choose A hA using fun i => Cone.sampling (B.circuits i) h₅ hR (hi i) hc x hρ
    (B.common i) B.pos
  refine ⟨A,?_⟩
  intro d c hcrit hrest
  choose F hF he using hcrit
  let U := fun (i : Fin k) h s => Y.localized (adjusted B hc) D x c (.inl i) h s - average B.L (F i h s)
  let V := fun j => Y.localized (adjusted B hc) D x c (.inr j)
  let P := fun (i : Fin k) h s =>
    average B.L (F i h s) - contribution C B.L (B.circuits i) h (s • x)
  have hu := Rate.sum Finset.univ U (fun i _ => (he i).rate)
  have hv := Rate.sum Finset.univ V (fun j _ => (hrest j).rate)
  have hp := (Rate.sum Finset.univ P (fun i _ => hA i _ (hF i))).lower
    (show target (m+1) ≤ ((m:ℝ)+1)/2-1/2 by simp only [target,Nat.cast_succ];linarith)
  obtain ⟨M,hM⟩ := (Y.reduced_split B hc H x c (target (m+1))).add ((hu.add hv).add hp)
  refine ⟨M,?_⟩
  filter_upwards [hM,self_mem_nhdsWithin] with h ha hh s hs
  have he' := ha s hs
  change 0 < h at hh
  simp only [U,V,P,Finset.sum_sub_distrib,sum_contribution B C _ hh,
    target,Nat.cast_succ] at he'
  refine le_trans (le_of_eq ?_) he'
  congr 1
  abel

end Polygon.Transfer.NormalForm.Sectors
