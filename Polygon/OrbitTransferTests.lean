import Polygon.OrbitTransferBand
import Polygon.OrbitEdgeStrings

/-! # Generation from oscillatory tests of the marked domain

The geometric hypothesis below is independent of the choice of invariant
coordinates, Taylor series and projection. Every leaf in the finite
algebraic and residue calculation uses the actual Dirichlet spectrum
on the marked family. The spectral transfer is uniform in all these
choices.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Tail OrbitMark OrbitMark.Closing OrbitFactor Wave

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {ι : Type} [Fintype ι] {d : ℕ}

/-- Residue calculations starting only from oscillatory bands. -/
inductive Calculation (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ) : (space n → ℝ) → Prop
  | wave (C : Cutoff) (r k : ℕ) (L amp phase : ℝ) (w : Fin k → ℝ)
      (ξ : Fin k → Dual ℝ ↥(space n))
      (h : Wave.Estimates (C.trace hn hR r d L amp phase) w ξ C.band d (5+(r:ℝ)/2)) :
      Calculation hn hR d (moment w ξ d)
  | add {f g} : Calculation hn hR d f → Calculation hn hR d g → Calculation hn hR d (f+g)
  | scale (c : ℝ) {f} : Calculation hn hR d f → Calculation hn hR d (c • f)
  | extend {I B : Set ℝ} {z t : ℝ} {f : ℝ → space n → ℝ}
      (hi : IsPreconnected I) (hz : z ∈ I) (ht : t ∈ I)
      (hf : ∀ u ∈ I, Grid.Degree d (f u))
      (ha : ∀ x, AnalyticOnNhd ℝ (fun u => f u x) I)
      (hb : ∃ᶠ u in 𝓝[≠] z, u ∈ B ∧ u ∈ I)
      (h : ∀ u ∈ B, Calculation hn hR d (f u)) : Calculation hn hR d (f t)
  | wrap {m : ℕ} (C : Junction (Fin m)) {u : ℝ} (hu : Mirror.Generic u)
      {g : ℝ → ℝ → Fin m → ℝ} {ξ : ℝ → ℝ → Fin m → Dual ℝ ↥(space n)}
      (hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ContinuousAt (fun s => g t s i) 0)
      (hg' : ∀ i, ContinuousAt (fun t => g t 0 i) 0)
      (hx : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i x, ContinuousAt (fun s => ξ t s i x) 0)
      (hx' : ∀ i x, ContinuousAt (fun t => ξ t 0 i x) 0)
      {B : ℝ → ℝ → Prop}
      (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ), B t s)
      (h : ∀ t s, B t s → Calculation hn hR d
        (moment (C.initial n u t s (g t s)) (ξ t s) d)) :
      Calculation hn hR d (moment (C.retained (g 0 0)) (ξ 0 0) d)

theorem Calculation.derive (Z : Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) {f : space n → ℝ} (h : Calculation hn hR d f) :
    Derivation n A.presentationMap (S.fullRow A) d f := by
  induction h with
  | wave C _ _ _ _ _ _ _ he => exact C.derive Z S A he
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale c _ h => exact .scale c h
  | extend hi hz ht hf ha hb _ h => exact .extend hi hz ht hf ha hb h
  | wrap C hu hg hg' hx hx' hb _ h => exact .wrap C hu hg hg' hx hx' hb h

structure Layout (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ) (u : ℝ)
    (target : space n → ℝ) where
  count : ℕ
  survivors : Finset (Fin count)
  occurs : survivors.Nonempty
  path : ℝ → ℝ → Fin count → Dual ℝ ↥(space n)
  paths : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i x, ContinuousAt (fun s => path t s i x) 0
  ends : ∀ i x, ContinuousAt (fun t => path t 0 i x) 0
  placement : ∀ i ∈ survivors, ∃ P : Placement n, ∀ g, P.Align g →
    ∀ x, path 0 0 i x = target (action n g⁻¹ x)
  wraps : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
    Calculation hn hR d (moment (fun i =>
      Pole.link (beta n) (Closing.amplitude n) u (u+1+s) *
      Pole.approaching (beta n) (Closing.amplitude n) (M n) u
        (if i ∈ survivors then 1/2 else -1/2) t s) (path t s) d)

def Layout.strings {u : ℝ} {target : space n → ℝ}
    (C : Layout hn hR d u target) (Z : Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) : Strings A (S.fullRow A) d u target where
  count := C.count
  survivors := C.survivors
  occurs := C.occurs
  path := C.path
  paths := C.paths
  ends := C.ends
  placement := C.placement
  wraps := C.wraps.mono fun _ ht => ht.mono fun _ hs => hs.derive Z S A

def OscillatoryTests (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∀ d, 0 < d → d ≤ n → ∃ D : Physical n, ∀ b u, D.toDevelopment.domain.valid b u →
    ∀ choice : Fin d → Mirror.Site n → ℤ, Nonempty (Layout hn hR d u (D.target hn b u choice))

theorem OscillatoryTests.strings (h : OscillatoryTests hn hR)
    (Z : Contours hn hR J) (S : MarkedSeries hn hR) : S.StringTests := by
  intro d hd hk
  obtain ⟨D,hD⟩ := h d hd hk
  refine ⟨D,fun b u hv choice => ?_⟩
  obtain ⟨C⟩ := hD b u hv choice
  exact ⟨C.strings Z S _⟩

theorem OscillatoryTests.generation (h : OscillatoryTests hn hR)
    (Z : Contours hn hR J) (S : MarkedSeries hn hR) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) :
    Generation (S.fullRow (Dihedral.invariants hn)) n :=
  S.generation_from_strings h₅ h₆ (h.strings Z S)

end Transfer
end Polygon
