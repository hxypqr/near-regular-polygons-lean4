import Polygon.OrbitWordParamCosWindows
import Polygon.OrbitHexWavePrune

/-! # Exact finite-speed pruning for cosine windows at every circuit order -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}


open Tail Hexagon.Packet.Spectral
attribute [local instance] Hexagon.Packet.Spectral.pathFinite

variable {D C : Cutoff}

theorem LocalStep.truncated_factors (K : Body) (hd : Away D) (δ h : ℝ)
    (l : List Step) (p : Hexagon.Packet.Spectral.Paths l) :
    (truncated K hd δ h).factors l p = sliced K (travel K hd h δ) l p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Fin a.count × Hexagon.Packet.Spectral.Paths l at p
    obtain ⟨i,p⟩ := p
    rw [factors,sliced,ih,truncated,mul_assoc]
    rfl

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {x : space n} {B : CircuitFamily n r k}

namespace Schedule
variable (S : Schedule B d) (hn : 3 ≤ n) (hR : Regular n R) (x : space n)
    (hc : Away C) (hd : Away D) (δ : ℝ)

open Classical in
def pruned (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ p : Hexagon.Packet.Spectral.Paths (S.stops h s) with
    S.assign h s p = i ∧ ¬Blocked δ (S.stops h s) p,
    localWord (domain hn hR x h s) (adjusted B hc) hd h δ (S.stops h s) p

theorem pruned_eq (i : Fin k ⊕ Fin d) :
    S.pruned hn hR x hc hd δ i = S.substituted (shortCos hn hR x hd δ) hc i := by
  classical
  funext h s
  simp only [substituted,shortCos,LocalStep.truncated_factors]
  unfold pruned
  apply Finset.sum_subset
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2.1⟩
  intro p hp hn'
  have hblocked : Blocked δ (S.stops h s) p := by
    by_contra he
    exact hn' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2,he⟩)
  exact blocked_trace _ _ _ _ _ _ hblocked

theorem blocked_remainder (i : Fin k ⊕ Fin d)
    (H : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      ∀ p, S.assign h s p = i → Blocked δ (S.stops h s) p) :
    Remainder r hn hR (adjusted B hc) x (S.substituted (shortCos hn hR x hd δ) hc i) := by
  classical
  rw [← S.pruned_eq]
  apply Remainder.zero
  filter_upwards [H] with h hh s hs
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hi,hp⟩ := (Finset.mem_filter.mp hp).2
  exact (hp (hh s hs p hi)).elim

/-- No assumptions on the trace of an itinerary crossing a spatial gap. -/
theorem of_pruned {Q : Fin k → LocalDensity → Prop} (H : Surrounds D C)
    (hp : 0 < δ) (hl : S.PolynomialStops)
    (hi : ∀ i, ∃ F, Q i F ∧ Remainder r hn hR (adjusted B hc) x
      (fun h s => S.pruned hn hR x hc H.away δ (.inl i) h s - average B.L (F h s)))
    (hj : ∀ j, Remainder r hn hR (adjusted B hc) x
      (S.pruned hn hR x hc H.away δ (.inr j))) :
    S.CosModels hn hR x hc H δ Q := by
  simp_rw [pruned_eq] at hi hj
  exact ⟨hp,hl,hi,hj⟩

end Schedule


end Polygon.Transfer.NormalForm
