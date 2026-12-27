import Polygon.OrbitWordParamConeTested
import Polygon.OrbitWordParamConePulseAssembly

/-! # Critical and noncritical blocks for the actual general-order trace -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Hexagon.Packet OrbitMark
open scoped ContDiff
variable {n m k d : ℕ} [NeZero n] {R : Body} {C : Cutoff}
variable {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C}
variable {B : CircuitFamily n (m+1) k}

namespace Cone

/-- All the choices in this structure exist for every strictly inward circuit.
The center of each physical test follows the two adjacent half-legs. -/
structure Sampling (D : Circuit n (m+1)) (C : Cutoff) (x : space n) (ρ : ℝ) where
  Y : Plan D C x
  aligned : Y.Matched
  s : Arms m
  admissible : Y.supports s
  midpoints : ∀ i, s i = lengths D 0 i / 2
  W : Fin (m+1) → Slab.Local
  narrow : ∀ i, duration D s i - ρ < (W i).W.lo ∧ (W i).W.hi < duration D s i + ρ
  b : V m → ℂ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  plateau : ∀ᶠ u in 𝓝 0, b u = 1

def Sampling.Tests {D : Circuit n (m+1)} {x : space n} {ρ : ℝ}
    (A : Sampling D C x ρ) (L : ℝ) (F : LocalDensity) :=
  Tested A.Y A.s A.W A.b L F

theorem sampling (D : Circuit n (m+1)) (hn : 5 ≤ n) (hR : Regular n R)
    (hi : Sectors.inward D) (hc : Away C) (x : space n) {ρ : ℝ} (hρ : 0 < ρ)
    {L : ℝ} (hL : totalLength D.legs 0 = L) (hpos : 0 < L) :
    ∃ A : Sampling D C x ρ, ∀ F, A.Tests L F →
      Rate (((m:ℝ)+1)/2-1/2) (fun h t =>
        average L (F h t) - contribution C L D h (t • x)) := by
  obtain ⟨Y,H,hs⟩ := matched_midpoints D hn hc x
  obtain ⟨W,b,hW,hb,hk,hb₀,he⟩ := H.average_rate hn hR hi hs hc hL hpos hρ
  exact ⟨⟨Y,H,_,hs,fun _ => rfl,W,hW,b,hb,hk,hb₀⟩,he⟩

end Cone

namespace Sectors
variable (S : Setup hn hR hc B)

/-- No asymptotic coefficient or estimate on the sum of the path groups is
assumed. The only remaining comparisons are between physical kernels. -/
theorem Setup.reduction (h₅ : 5 ≤ n) (hi : ∀ i, inward (B.circuits i))
    (x : space n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : ∀ i, Cone.Sampling (B.circuits i) C x ρ,
      ∀ {d : ℕ} (c : S.Assignment d),
      (∀ i, ∃ F : LocalDensity, (A i).Tests B.L F ∧
        Remainder (m+1) hn hR (adjusted B hc) x
          (fun h s => S.pulseBlock x c (.inl i) h s - average B.L (F h s))) →
      (∀ j, Remainder (m+1) hn hR (adjusted B hc) x (S.pulseBlock x c (.inr j))) →
      Rate (((m:ℝ)+1)/2-3/4)
        (fun h s => B.unscaled C hn hR h (s • x) -
          h^(((m:ℝ)+1)/2-1) • B.geometric C h (s • x)) := by
  choose A hA using fun i => Cone.sampling (B.circuits i) h₅ hR (hi i) hc x hρ
    (B.common i) B.pos
  refine ⟨A,?_⟩
  intro d c hcrit hrest
  choose F hF he using hcrit
  let U := fun (i : Fin k) h s => S.pulseBlock x c (.inl i) h s - average B.L (F i h s)
  let V := fun j => S.pulseBlock x c (.inr j)
  let P := fun (i : Fin k) h s =>
    average B.L (F i h s) - contribution C B.L (B.circuits i) h (s • x)
  have hu := Rate.sum Finset.univ U (fun i _ => (he i).rate)
  have hv := Rate.sum Finset.univ V (fun j _ => (hrest j).rate)
  have hp := (Rate.sum Finset.univ P (fun i _ => hA i _ (hF i))).lower
    (show target (m+1) ≤ ((m:ℝ)+1)/2-1/2 by simp only [target,Nat.cast_succ];linarith)
  obtain ⟨M,hM⟩ := (S.sector_estimate x (target (m+1))).rate.add ((hu.add hv).add hp)
  refine ⟨M,?_⟩
  filter_upwards [hM,S.pulse_split x c,self_mem_nhdsWithin] with h ha hb hh s hs
  have he' := ha s hs
  change 0 < h at hh
  simp only [U,V,P,hb s hs,Finset.sum_sub_distrib,sum_contribution B C _ hh,
    target,Nat.cast_succ] at he'
  refine le_trans (le_of_eq ?_) he'
  congr 1
  abel

end Sectors

end Polygon.Transfer.NormalForm
