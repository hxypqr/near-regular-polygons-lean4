import Polygon.CapacityBesselBoundaryMode

/-! Moving domains specified by regular representatives, boundary
values and inclusions of geometric charts. All differential equations
for these representatives are consequences. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

namespace Dirichlet

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

structure BoundaryModes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  represents : ∀ i j, ScalarMode F i j (u i j)
  nonzero : ∀ i, ∀ p ∈ interior (F.outer i).pts, u i 0 p ≠ 0
  smooth : ∀ i j, ∀ p ∈ interior (F.outer i).pts, DifferentiableAt ℝ (u i j) p
  patches : ∀ j, ∃ (ρ δ c : ℝ) (L : ℝ≥0), 0 < ρ ∧ 0 < δ ∧ 0 < c ∧
    ∀ i, ∀ p ∈ interior (F.outer i).pts,
      RegularChart (u i j) (u i 0) p c L ∨ SidePatch F i j (u i j) (u i 0) p ρ δ L
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun i => u i j p) atTop (𝓝 (v j p))

def BoundaryModes.planar (M : BoundaryModes F) : PlanarModes F :=
  ⟨M.u,M.v,M.represents,M.nonzero,M.smooth,fun j => by
    obtain ⟨ρ,δ,c,L,hρ,hδ,hc,h⟩ := M.patches j
    exact ⟨ρ,δ,c,L,hρ,hδ,hc,fun i p hp => (h i p hp).imp_right
      (fun a => a.planar (M.represents i j) (M.represents i 0))⟩,
    M.limit_nonzero,M.converges⟩

def BoundaryArc (M : BoundaryModes F) (ν₀ : ℝ) : Prop :=
  ∃ (δ ρ : ℝ) (L : ℝ≥0), 0 < δ ∧ 0 < ρ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (P i).pts.extremePoints ℝ,
      ∃ S : Bessel.Chart, S.vertex = optimal (K i) R v ∧ S.ρ = ρ ∧
        S.ν ≤ ν₀ + η ∧ S.SmoothSides (M.u i 0) ∧ eigen (P i) 0 * S.ρ^2 ≤ 1 ∧
        S.Ground (M.u i 0) δ L ∧ S.cut S.ρ ⊆ interior (F.outer i).pts

theorem BoundaryArc.mode {M : BoundaryModes F} {ν₀ : ℝ} (H : BoundaryArc M ν₀) :
    ModeArc M.planar ν₀ := by
  obtain ⟨δ,ρ,L,hδ,hρ,hh⟩ := H
  refine ⟨δ,ρ,L,hδ,hρ,?_⟩
  intro η he
  filter_upwards [hh η he] with i hi v hv
  obtain ⟨S,hv',hr,hν,h,h₁,hp,hs⟩ := hi v hv
  exact ⟨S,hv',hr,hν,(M.represents i 0).classical hs h,h₁,hp,hs⟩

end Dirichlet

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def BoundaryInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      ∃ (M : BoundaryModes S.family) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
        (∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x)) ∧
        (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
        BoundaryArc M ((n:ℝ)/(n-2:ℝ))

theorem BoundaryInputs.mode {hn : 3 ≤ n} {hR : Regular n R}
    (h : BoundaryInputs hn hR U g q) : ModeInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,M,b,hr,hb,hf,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,M.planar,b,hr,hb,hf,ha.mode⟩

theorem BoundaryInputs.bessel {hn : 3 ≤ n} {hR : Regular n R}
    (h : BoundaryInputs hn hR U g q) : BesselInputs hn hR U g q :=
  h.mode.bessel

theorem BoundaryInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : BoundaryInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.bessel.hinge he hq

end Polygon.Capacity
