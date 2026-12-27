import Polygon.OrbitWordParamAngular
import Polygon.OrbitWordParamOffAxis
import Polygon.OrbitWordParamSchedule
import Polygon.OrbitWordParamSmoothWindows

/-! # Local propagation errors and the exact decomposition of arbitrary-order traces -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Strict

variable {n k d r : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C : Cutoff} {x : space n}

/-- Local errors with no global bound on their sum among the assumptions. -/
inductive Remainder (r : ℕ) (hn : 3 ≤ n) (hR : Regular n R) (C : Cutoff) (x : space n) :
    (ℝ → ℝ → ℂ) → Prop
  | zero {f} (H : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, f h s = 0) :
      Remainder r hn hR C x f
  | linear {X : Type} [MeasurableSpace X] {f} (G : Gap X f)
      (enough : target r ≤ G.gain*G.order - G.loss) : Remainder r hn hR C x f
  | exterior {X : Type} [MeasurableSpace X] {f} (G : Exterior X f)
      (enough : target r ≤ (1-G.α-G.β)*G.order - G.loss) : Remainder r hn hR C x f
  | clearance {X : Type} [MeasurableSpace X] {f} (G : Clearance X f)
      (enough : target r ≤ (1-G.α-G.β)*G.order - G.loss) : Remainder r hn hR C x f
  | operator {f} (H : OperatorError hn hR C x (target r) f) : Remainder r hn hR C x f
  | extra {f} (H : Extra r f) : Remainder r hn hR C x f
  | add {f g} (H : Remainder r hn hR C x f) (G : Remainder r hn hR C x g) :
      Remainder r hn hR C x (fun h s => f h s + g h s)

theorem Remainder.rate {f} (H : Remainder r hn hR C x f) : Rate (target r) f := by
  induction H with
  | zero h =>
    refine ⟨0,?_⟩
    filter_upwards [h] with h hh s hs
    simp [hh s hs]
  | linear G ha => exact (gap_rate G).lower ha
  | exterior G ha => exact (exterior_rate G).lower ha
  | clearance G ha => exact (clearance_rate G).lower ha
  | operator H => exact H.rate
  | extra H => exact H.rate
  | add _ _ u v => exact u.add v

abbrev LocalDensity := ℝ → ℝ → ℝ → ℝ → ℂ

namespace Schedule
variable [NeZero r] {B : CircuitFamily n r k} {S : Schedule B d} {hc : Away C}

structure Models (S : Schedule B d) (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    (x : space n) (Q : Fin k → LocalDensity → Prop) : Prop where
  critical : ∀ i, ∃ F, Q i F ∧ Remainder r hn hR (adjusted B hc) x
    (fun h s => S.block hn hR hc x (.inl i) h s - average B.L (F h s))
  discarded : ∀ j, Remainder r hn hR (adjusted B hc) x (S.block hn hR hc x (.inr j))

theorem Models.assemble {Q : Fin k → LocalDensity → Prop} (H : S.Models hn hR hc x Q) :
    ∃ F : Fin k → LocalDensity, (∀ i, Q i (F i)) ∧ Rate (target r)
      (fun h s => B.unscaled C hn hR h (s • x) - ∑ i, average B.L (F i h s)) := by
  choose F hF he using H.critical
  refine ⟨F,hF,?_⟩
  let G := fun (i : Fin k) h s => S.block hn hR hc x (.inl i) h s - average B.L (F i h s)
  let V := fun j => S.block hn hR hc x (.inr j)
  have hg := Rate.sum univ G (fun i _ => (he i).rate)
  have hv := Rate.sum univ V (fun j _ => (H.discarded j).rate)
  obtain ⟨A,hA⟩ := hg.add hv
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh s hs
  rw [S.split hn hR hc x hh,add_sub_right_comm]
  simpa only [G,V,sum_sub_distrib] using ha s hs
end Schedule

def LocalPropagation (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    {r : ℕ} [NeZero r] (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∀ x, ∃ d, ∃ S : Schedule B d,
      S.Models hn hR hc x (fun i => JetPatched (B.circuits i) C B.L x)

variable [NeZero r] {B : CircuitFamily n r k} {hc : Away C}

theorem LocalPropagation.jets (H : LocalPropagation hn hR hc B) : JetWindows hn hR C B := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∀ x, ∃ d, ∃ S : Schedule B d,
      S.Models hn hR hc x (fun i => JetPatched (B.circuits i) C B.L x) at H
    change ∀ x, Nonempty (JetTrace hn hR B C x)
    intro y
    obtain ⟨d,S,hS⟩ := H y
    obtain ⟨F,hF,he⟩ := hS.assemble
    exact ⟨F,by simpa only [target,Nat.cast_succ] using he,hF⟩

theorem LocalPropagation.approximation (H : LocalPropagation hn hR hc B) :
    B.Approximation C hn hR := H.jets.approximation hc

theorem LocalPropagation.word (H : LocalPropagation hn hR hc B) (j : ℕ) :
    WordProof hn hR j (Wave.moment B.W B.first j) := H.jets.word hc j

end Polygon.Transfer.NormalForm
