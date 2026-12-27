import Polygon.OrbitSpatialSelectedObservation
import Polygon.OrbitSpatialLeadingTrace
import Polygon.OrbitSpatialCompare

/-! # Comparison with the physical tests only at the exact number of visits -/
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

open Shear Shear.Axis CornerPlan
variable {m j : ℕ}

variable {S : Window.Schedule (P.n+1)} {X : Fin (S.degree+1) → Plane}
    {e : Fin (S.degree+1) → Fin N} {l : Fin (S.degree+1) → Beam.Image}
    {d η : ℝ} {Y : Mesh P} {Z : Slab} {σ : Accuracy P}


namespace Mesh
open scoped Classical

variable {w : Y.SlotWord S} {U : Y.Anchors} {ρ : Accuracy P}


variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {M : CircuitFamily N (m+1) j} {hc : Away C}

def MidpointComparison (Y : Mesh P) (M : CircuitFamily N (m+1) j) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (Z : Slab) (σ : Accuracy P)
    (η : ℝ) (U : Y.Anchors) (hc : Away C) (D : Cutoff) (x : space N) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ A : ∀ i, Sampling (M.circuits i) C x d,
    ∃ f : Fin j → LocalDensity, (∀ i, (A i).Tests M.L (f i)) ∧
      Remainder (m+1) hn hR (adjusted M hc) x (fun h s =>
        Y.leadingTrace (m+1) r F Z σ η U (adjusted M hc) D x h s -
          ∑ i, average M.L (f i h s))

theorem MidpointComparison.rate (h₅ : 5 ≤ N) (hi : ∀ i, inward (M.circuits i))
    {x : space N} (hm : Y.MidpointComparison M r F Z σ η U hc D x) :
    Rate (target (m+1)) (fun h s => Y.leadingTrace (m+1) r F Z σ η U (adjusted M hc) D x h s -
      h^(((m:ℝ)+1)/2-1) • M.geometric C h (s • x)) := by
  obtain ⟨d,hd,ht⟩ := hm
  choose A hA using fun i => Cone.sampling (M.circuits i) h₅ hR (hi i) hc x hd
    (M.common i) M.pos
  obtain ⟨f,hf,he⟩ := ht A
  let G := fun (i : Fin j) h s =>
    average M.L (f i h s) - contribution C M.L (M.circuits i) h (s • x)
  have hp := (Rate.sum Finset.univ G (fun i _ => hA i _ (hf i))).lower
    (show target (m+1) ≤ ((m:ℝ)+1)/2-1/2 by simp only [target,Nat.cast_succ];linarith)
  obtain ⟨B,hB⟩ := he.rate.add hp
  refine ⟨B,?_⟩
  filter_upwards [hB,self_mem_nhdsWithin] with h ha hh s hs
  change 0 < h at hh
  simpa only [G,Finset.sum_sub_distrib,sum_contribution M C _ hh,
    sub_add_sub_cancel,Nat.cast_succ] using ha s hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors

