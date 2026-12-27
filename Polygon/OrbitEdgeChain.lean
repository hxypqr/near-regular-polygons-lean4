import Polygon.OrbitEdgeWrap

/-! # Iterating mirror compression from wave tests

A derivation begins with actual wave tests. It is closed under finite
linear combinations, continuation of cleared analytic identities and
the two successive residues at each mirror layer. The conclusion is
membership in the projected cycle span.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Filter Topology Module Wave

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] {k n d : ℕ}
    {P : Presentation E U k} {a : ℝ → U}

inductive Derivation (n : ℕ) (P : Presentation E U k) (a : ℝ → U) (d : ℕ) :
    (E → ℝ) → Prop
  | wave (C : Input P a d) : Derivation n P a d (moment C.weight C.covector d)
  | add {f g} : Derivation n P a d f → Derivation n P a d g → Derivation n P a d (f+g)
  | scale (r : ℝ) {f} : Derivation n P a d f → Derivation n P a d (r • f)
  | extend {I B : Set ℝ} {z r : ℝ} {f : ℝ → E → ℝ}
      (hi : IsPreconnected I) (hz : z ∈ I) (hr : r ∈ I)
      (hf : ∀ t ∈ I, Grid.Degree d (f t))
      (ha : ∀ x, AnalyticOnNhd ℝ (fun t => f t x) I)
      (hb : ∃ᶠ t in 𝓝[≠] z, t ∈ B ∧ t ∈ I)
      (h : ∀ t ∈ B, Derivation n P a d (f t)) : Derivation n P a d (f r)
  | wrap {m : ℕ} (C : Junction (Fin m)) {u : ℝ} (hu : Mirror.Generic u)
      {g : ℝ → ℝ → Fin m → ℝ} {ξ : ℝ → ℝ → Fin m → Dual ℝ E}
      (hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ContinuousAt (fun s => g t s i) 0)
      (hg' : ∀ i, ContinuousAt (fun t => g t 0 i) 0)
      (hx : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i x, ContinuousAt (fun s => ξ t s i x) 0)
      (hx' : ∀ i x, ContinuousAt (fun t => ξ t 0 i x) 0)
      {B : ℝ → ℝ → Prop}
      (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ), B t s)
      (h : ∀ t s, B t s → Derivation n P a d
        (moment (C.initial n u t s (g t s)) (ξ t s) d)) :
      Derivation n P a d (moment (C.retained (g 0 0)) (ξ 0 0) d)

variable [FiniteDimensional ℝ E]

theorem Derivation.mem (hn : 5 ≤ n) (h₆ : n ≠ 6) {f : E → ℝ}
    (h : Derivation n P a d f) : P.project f ∈ cycleSpan P a d := by
  induction h with
  | wave C => exact Submodule.subset_span ⟨C,rfl⟩
  | add _ _ h g => rw [map_add];exact (cycleSpan P a d).add_mem h g
  | scale r _ h => rw [map_smul];exact (cycleSpan P a d).smul_mem _ h
  | extend hi hz hr hf ha hb _ ih =>
    exact continue_span hi hz hf ha (hb.mono fun t ht => ⟨ht.2,ih t ht.1⟩) _ hr
  | wrap C hu hg hg' hx hx' hb _ ih =>
    exact C.wrap hn h₆ hu hg hg' hx hx'
      (hb.mono fun t ht => ht.mono fun s hs => ih t s hs)

end Closing
end OrbitMark
end Polygon
