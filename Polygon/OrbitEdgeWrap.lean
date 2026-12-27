import Polygon.OrbitEdgeAttach

/-! # One full layer of nested mirror-string compression

At the first divisor only an attached, equal-sign left side survives.
At the second, the two endpoints coincide, so an attachment to the
left endpoint gives no further pole. The remaining placements have
the middle block between two same-sign sides.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Filter Topology Module Wave

structure Junction (Γ : Type) where
  uv : Γ → Contact
  vw : Γ → Contact
  uw : Γ → Contact
  outside : ∀ i, uv i = .same → vw i = .same → uw i = .absent

namespace Junction
open Contact

variable {Γ E U : Type} [Fintype Γ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup U] [Module ℝ U] {k d n : ℕ} {P : Presentation E U k} {a : ℝ → U}
  {u : ℝ} (C : Junction Γ)

def initial (n : ℕ) (u t s : ℝ) (g : Γ → ℝ) (i : Γ) :=
  factor n u (u+1+s) (C.uv i) * factor n (u+1+s) (u+t) (C.vw i) *
    factor n u (u+t) (C.uw i) * g i

def partialWeight (n : ℕ) (u t : ℝ) (g : Γ → ℝ) (i : Γ) :=
  (if C.uv i = same then 1 else 0) * factor n (u+1) (u+t) (C.vw i) *
    factor n u (u+t) (C.uw i) * g i

def retained (g : Γ → ℝ) (i : Γ) :=
  if C.uv i = same ∧ C.vw i = same then g i else 0

variable {g : ℝ → ℝ → Γ → ℝ}

theorem first (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Mirror.Generic u)
    (hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ContinuousAt (fun s => g t s i) 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, Tendsto
      (fun s => normal n s * C.initial n u t s (g t s) i) (𝓝[≠] (0:ℝ))
      (𝓝 (C.partialWeight n u t (g t 0) i)) := by
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i,
      ContinuousAt (fun s => factor n (u+1+s) (u+t) (C.vw i)) 0 :=
    eventually_all.mpr fun i => punctured hn u _
  filter_upwards [hh,hg] with t h h'
  intro i
  have ht := ((((left hn h₆ hu (C.uv i)).mul
    ((h i).tendsto.mono_left nhdsWithin_le_nhds)).mul_const (factor n u (u+t) (C.uw i))).mul
      ((h' i).tendsto.mono_left nhdsWithin_le_nhds))
  simpa only [initial,partialWeight,mul_assoc,add_zero] using ht

omit [Fintype Γ] in
theorem second (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Mirror.Generic u)
    (hg : ∀ i, ContinuousAt (fun t => g t 0 i) 0) (i : Γ) :
    Tendsto (fun t => normal n (-t) * C.partialWeight n u t (g t 0) i)
      (𝓝[≠] (0:ℝ)) (𝓝 (C.retained (g 0 0) i)) := by
  have ht := ((((right hn h₆ hu (C.vw i)).const_mul
    (if C.uv i = same then 1 else 0)).mul
      ((at_zero hn hu (C.uw i)).tendsto.mono_left nhdsWithin_le_nhds)).mul
        ((hg i).tendsto.mono_left nhdsWithin_le_nhds))
  have he : (if C.uv i = same then (1:ℝ) else 0) * (if C.vw i = same then 1 else 0) *
      factor n u (u+0) (C.uw i) * g 0 0 i = C.retained (g 0 0) i := by
    by_cases h : C.uv i = same
    · by_cases h' : C.vw i = same
      · simp [h,h',C.outside i h h',factor,retained]
      · simp [h',retained]
    · simp [h,retained]
  rw [← he]
  apply ht.congr'
  filter_upwards with t
  unfold partialWeight
  ring

theorem wrap (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Mirror.Generic u)
    {ξ : ℝ → ℝ → Γ → Dual ℝ E}
    (hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ContinuousAt (fun s => g t s i) 0)
    (hg' : ∀ i, ContinuousAt (fun t => g t 0 i) 0)
    (hx : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i x, ContinuousAt (fun s => ξ t s i x) 0)
    (hx' : ∀ i x, ContinuousAt (fun t => ξ t 0 i x) 0)
    (hr : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      P.project (moment (C.initial n u t s (g t s)) (ξ t s) d) ∈ cycleSpan P a d) :
    P.project (moment (C.retained (g 0 0)) (ξ 0 0) d) ∈ cycleSpan P a d := by
  have h : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      P.project (moment (C.partialWeight n u t (g t 0)) (ξ t 0) d) ∈ cycleSpan P a d := by
    filter_upwards [C.first hn h₆ hu hg,hx,hr] with t hw hξ hm
    exact residue_regular (c:=normal n) (W:=fun s => C.initial n u t s (g t s))
      (ξ:=ξ t) hm hw (fun i x => (hξ i x).tendsto.mono_left nhdsWithin_le_nhds)
  exact residue_regular (c:=fun t => normal n (-t))
    (W:=fun t => C.partialWeight n u t (g t 0)) (ξ:=fun t => ξ t 0)
    h (C.second hn h₆ hu hg') (fun i x => (hx' i x).tendsto.mono_left nhdsWithin_le_nhds)

end Junction
end Closing
end OrbitMark
end Polygon
