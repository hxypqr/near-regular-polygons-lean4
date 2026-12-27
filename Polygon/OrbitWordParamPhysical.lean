import Polygon.OrbitWordParamPatches

/-! # Trace formula from radial patches before applying the normal Jacobians -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {C : Cutoff} {x : space n}

structure PatchedTrace (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n (m+1) k)
    (C : Cutoff) (x : space n) where
  localTrace : Fin k → ℝ → ℝ → ℝ → ℝ → ℂ
  split : Rate (((m:ℝ)+1)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
    ∑ i, average B.L (localTrace i h s))
  strict : ∀ i, Patched (B.circuits i) C B.L x (localTrace i)

variable {B : CircuitFamily n (m+1) k}

theorem PatchedTrace.remainder (T : PatchedTrace hn hR B C x) (hc : Away C) :
    Rate (((m:ℝ)+1)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
      h^(((m:ℝ)+1)/2-1) • B.geometric C h (s • x)) := by
  let F := fun (i : Fin k) (h s : ℝ) =>
    average B.L (T.localTrace i h s) - contribution C B.L (B.circuits i) h (s • x)
  have he (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) : Rate (((m:ℝ)+1)/2-1/2) (F i) :=
    (T.strict i).integral hn hc B.pos
  have hr := T.split.add ((Rate.sum univ F he).lower
    (show ((m:ℝ)+1)/2-3/4 ≤ ((m:ℝ)+1)/2-1/2 by linarith))
  obtain ⟨A,hA⟩ := hr
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh s hs
  change 0 < h at hh
  simpa only [F,Finset.sum_sub_distrib,sub_add_sub_cancel,sum_contribution B C _ hh] using ha s hs

theorem PatchedTrace.approximation (hc : Away C) (H : ∀ x, Nonempty (PatchedTrace hn hR B C x)) :
    B.Approximation C hn hR := by
  intro y
  simpa only [Nat.cast_succ,Rate] using (H y).some.remainder hc

def PhysicalWindows (hn : 3 ≤ n) (hR : Regular n R) (C : Cutoff) {r : ℕ} [NeZero r]
    (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∀ x, Nonempty (PatchedTrace hn hR B C x)

theorem PhysicalWindows.approximation {r : ℕ} [NeZero r] {B : CircuitFamily n r k}
    (H : PhysicalWindows hn hR C B) (hc : Away C) : B.Approximation C hn hR := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact PatchedTrace.approximation hc H

theorem PhysicalWindows.word {r : ℕ} [NeZero r] {B : CircuitFamily n r k}
    (H : PhysicalWindows hn hR C B) (hc : Away C) (d : ℕ) :
    WordProof hn hR d (Wave.moment B.W B.first d) :=
  (H.approximation hc).word hc d

end Polygon.Transfer.NormalForm
