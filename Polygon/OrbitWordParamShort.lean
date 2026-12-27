import Polygon.OrbitWordParamSubstitutionModes

/-! # Stationary phase for models constructed one short step at a time -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n k d r : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C : Cutoff} {x : space n} {B : CircuitFamily n r k} {hc : Away C}

namespace Schedule

structure ShortModels (S : Schedule B d) (A : ShortTime hn hR x) (hc : Away C)
    (Q : Fin k → LocalDensity → Prop) : Prop where
  small : S.Accurate A ∨ S.AccurateModes (C:=C) A
  critical : ∀ i, ∃ F, Q i F ∧ Remainder r hn hR (adjusted B hc) x
    (fun h s => S.substituted A hc (.inl i) h s - average B.L (F h s))
  discarded : ∀ j, Remainder r hn hR (adjusted B hc) x (S.substituted A hc (.inr j))

theorem ShortModels.assemble {S : Schedule B d} {A : ShortTime hn hR x}
    {Q : Fin k → LocalDensity → Prop} (H : S.ShortModels A hc Q) :
    ∃ F : Fin k → LocalDensity, (∀ i, Q i (F i)) ∧ Rate (target r)
      (fun h s => B.unscaled C hn hR h (s • x) - ∑ i, average B.L (F i h s)) := by
  choose F hF he using H.critical
  refine ⟨F,hF,?_⟩
  let G := fun (i : Fin k) h s => S.substituted A hc (.inl i) h s - average B.L (F i h s)
  let V := fun j => S.substituted A hc (.inr j)
  have hg := Rate.sum univ G (fun i _ => (he i).rate)
  have hv := Rate.sum univ V (fun j _ => (H.discarded j).rate)
  have hu := S.defect_rate A hc H.small
  obtain ⟨M,hM⟩ := hu.add (hg.add hv)
  refine ⟨M,?_⟩
  filter_upwards [hM] with h ha s hs
  have hs' := ha s hs
  simp only [G,V,sum_sub_distrib,defectTrace] at hs'
  refine le_trans (le_of_eq ?_) hs'
  congr 1
  abel

end Schedule

def ShortPropagation (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    {r : ℕ} [NeZero r] (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∀ x, ∃ d, ∃ (S : Schedule B d) (A : ShortTime hn hR x),
      S.ShortModels A hc (fun i => JetPatched (B.circuits i) C B.L x)

theorem ShortPropagation.jets (H : ShortPropagation hn hR hc B) : JetWindows hn hR C B := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∀ x, ∃ d, ∃ (S : Schedule B d) (A : ShortTime hn hR x),
      S.ShortModels A hc (fun i => JetPatched (B.circuits i) C B.L x) at H
    change ∀ x, Nonempty (JetTrace hn hR B C x)
    intro y
    obtain ⟨d,S,A,hS⟩ := H y
    obtain ⟨F,hF,he⟩ := hS.assemble
    exact ⟨F,by simpa only [target,Nat.cast_succ] using he,hF⟩

theorem ShortPropagation.approximation (H : ShortPropagation hn hR hc B) :
    B.Approximation C hn hR := H.jets.approximation hc

theorem ShortPropagation.word (H : ShortPropagation hn hR hc B) (j : ℕ) :
    WordProof hn hR j (Wave.moment B.W B.first j) := H.jets.word hc j

end Polygon.Transfer.NormalForm
