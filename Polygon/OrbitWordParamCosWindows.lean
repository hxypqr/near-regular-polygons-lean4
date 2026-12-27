import Polygon.OrbitWordParamLocalCos

/-! # Trace windows using only short-time cosine kernels at every spatial step -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}


open Tail Hexagon.Packet.Spectral

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C D : Cutoff} {x : space n} {B : CircuitFamily n r k} {hc : Away C}

/-- Schedules now use genuine compact-time cosine integrals exclusively.
The frequency extension is any cutoff equal to one on the active band. -/
structure Schedule.CosModels (S : Schedule B d) (hn : 3 ≤ n) (hR : Regular n R)
    (x : space n) (hc : Away C) (H : Surrounds D C) (δ : ℝ)
    (Q : Fin k → LocalDensity → Prop) : Prop where
  positive : 0 < δ
  steps : S.PolynomialStops
  critical : ∀ i, ∃ F, Q i F ∧ Remainder r hn hR (adjusted B hc) x
    (fun h s => S.substituted (shortCos hn hR x H.away δ) hc (.inl i) h s - average B.L (F h s))
  discarded : ∀ i, Remainder r hn hR (adjusted B hc) x
    (S.substituted (shortCos hn hR x H.away δ) hc (.inr i))

theorem Schedule.CosModels.short {S : Schedule B d} {H : Surrounds D C} {δ : ℝ}
    {Q : Fin k → LocalDensity → Prop} (L : S.CosModels hn hR x hc H δ Q) :
    S.ShortModels (shortCos hn hR x H.away δ) hc Q :=
  ⟨Or.inr (truncation H L.positive L.steps),L.critical,L.discarded⟩

def CosinePropagation (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    {r : ℕ} [NeZero r] (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∀ x, ∃ d, ∃ (S : Schedule B d) (D : Cutoff) (H : Surrounds D C) (δ : ℝ),
      S.CosModels hn hR x hc H δ (fun i => JetPatched (B.circuits i) C B.L x)

theorem CosinePropagation.short (H : CosinePropagation hn hR hc B) :
    ShortPropagation hn hR hc B := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∀ x, ∃ d, ∃ (S : Schedule B d) (D : Cutoff) (T : Surrounds D C) (δ : ℝ),
      S.CosModels hn hR x hc T δ (fun i => JetPatched (B.circuits i) C B.L x) at H
    change ∀ x, ∃ d, ∃ (S : Schedule B d) (A : ShortTime hn hR x),
      S.ShortModels A hc (fun i => JetPatched (B.circuits i) C B.L x)
    intro y
    obtain ⟨d,S,D,T,δ,h⟩ := H y
    exact ⟨d,S,_,h.short⟩

theorem CosinePropagation.approximation (H : CosinePropagation hn hR hc B) :
    B.Approximation C hn hR := H.short.approximation

theorem CosinePropagation.word (H : CosinePropagation hn hR hc B) (j : ℕ) :
    WordProof hn hR j (Wave.moment B.W B.first j) := H.short.word j


end Polygon.Transfer.NormalForm
