import Polygon.CapacityBesselArc
import Polygon.CapacityBesselPatch
import Polygon.CapacitySeriesInputs

/-! The boundary analysis with angular moment equations in place of
all Fourier convergence and Bessel expansion hypotheses. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

namespace Dirichlet

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}
    {g : ℕ → Boundary R → ℝ}

structure BesselModes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  represents : ∀ i j, ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts →
    inclusion A ((F.spaces.pair i).outerMode j) p = u i j p
  nonzero : ∀ i, ∀ p ∈ interior (F.outer i).pts, u i 0 p ≠ 0
  smooth : ∀ i j, ∀ p ∈ interior (F.outer i).pts, DifferentiableAt ℝ (u i j) p
  patches : ∀ j, ∃ (ρ δ c : ℝ) (L : ℝ≥0), 0 < ρ ∧ 0 < δ ∧ 0 < c ∧
    ∀ i, ∀ p ∈ interior (F.outer i).pts,
      RegularChart (u i j) (u i 0) p c L ∨ BesselPatch (u i j) (u i 0) p ρ δ L
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun i => u i j p) atTop (𝓝 (v j p))

def BesselModes.series (M : BesselModes F) : SeriesModes F :=
  ⟨M.u,M.v,M.represents,M.nonzero,M.smooth,fun j => by
    obtain ⟨ρ,δ,c,L,hρ,hδ,hc,h⟩ := M.patches j
    exact ⟨ρ,δ,c,L,hρ,hδ,hc,fun i p hp => (h i p hp).imp_right BesselPatch.sector⟩,
    M.limit_nonzero,M.converges⟩

def BesselData (F : Family A R P K) (g : ℕ → Boundary R → ℝ) : Prop :=
  ∃ (M : BesselModes F) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
    ∀ j x, BesselValue R x.val (M.v j) (M.v 0) (b j x)

theorem BesselData.series (h : BesselData F g) : SeriesData F g := by
  obtain ⟨M,b,hr,hb⟩ := h
  exact ⟨M.series,b,hr,fun j x => (hb j x).boundary⟩

end Dirichlet
open Dirichlet

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def BesselInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      BesselData S.family g ∧
      (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
      BesselArc (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem BesselInputs.series {hn : 3 ≤ n} {hR : Regular n R}
    (h : BesselInputs hn hR U g q) : SeriesInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,hi,hf,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,hi.series,hf,ha.midpoint⟩

theorem BesselInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : BesselInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.series.hinge he hq

end Polygon.Capacity
