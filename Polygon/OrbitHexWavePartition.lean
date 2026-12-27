import Polygon.OrbitHexWaveStrip
import Polygon.OrbitHexWaveGap
import Polygon.OrbitHexWaveExterior

/-! A chart-level criterion for hexagonal generation. The four strict
passages use pointwise kernel bounds. The discarded pieces use a lower
bound on the phase derivative and a finite number of symbol derivatives. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Transfer OrbitMark Physical

/-- An excluded region with a distinguished nonstationary coordinate. -/
inductive Discarded : (ℝ → ℝ → ℂ) → Prop
  | linear {X : Type} [MeasurableSpace X] {f} (W : Strict.Gap X f) : Discarded f
  | nonlinear {X : Type} [MeasurableSpace X] {f} (W : Strict.Exterior X f) : Discarded f

theorem Discarded.rate {f} (h : Discarded f) : Rate 1 f := by
  cases h with
  | linear W => exact W.rate
  | nonlinear W => exact W.rate

variable {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {x : space 6}

structure Partition (hn : 3 ≤ 6) (hR : Regular 6 R) (U : Routes j) (C : Cutoff)
    (x : space 6) where
  localTrace : Circuit 6 3 → ℝ → ℝ → ℝ → ℝ → ℂ
  strict : ∀ D ∈ U.pool, StrictWindow D C (baseLength (trials j)) x (localTrace D)
  four : ℕ
  extra : Fin four → ℝ → ℝ → ℂ
  windows : ∀ i, Strict.LocalKernels (extra i)
  rest : ℕ
  excluded : Fin rest → ℝ → ℝ → ℂ
  nonstationary : ∀ i, Discarded (excluded i)
  split : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    raw hn hR C (baseLength (trials j)) h (s • x) =
      (∑ D ∈ U.pool, average (baseLength (trials j)) (localTrace D h s)) +
        (∑ i, extra i h s) + ∑ i, excluded i h s

def Partition.localization (T : Partition hn hR U C x) : Localization hn hR U C x where
  localTrace := T.localTrace
  strict := T.strict
  count := T.four
  extra := T.extra
  windows i := (T.windows i).angular
  excluded h s := ∑ i, T.excluded i h s
  off := Rate.sum Finset.univ T.excluded (fun i _ => (T.nonstationary i).rate)
  split := T.split

def Partitions (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧
    ∀ x, Nonempty (Partition hn hR U C x)

theorem Partitions.localizations (H : Partitions hn hR) : Localizations hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  exact ⟨C,U,hc,fun x => (h x).map Partition.localization⟩

theorem Partitions.closed (H : Partitions hn hR) : Physical.Bounds hn hR :=
  H.localizations.closed

open OrbitFactor Wave

theorem Partitions.generation (H : Partitions hn hR) {ι : Type} [Fintype ι] (A : Invariants 6 ι)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space 6 →L[ℝ] W}
    (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) 6 :=
  Graded.generation A H.closed Z S

end Polygon.Hexagon.Packet
