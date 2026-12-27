import Polygon.CapacityBesselInputs
import Polygon.CapacityBesselPlanarArc

/-! A formulation of the corner hypotheses with a classical planar
eigenvalue equation and pointwise boundary data. The Fourier expansion
and all required derivatives are conclusions. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

namespace Dirichlet
open Real

def PlanarPatch (f g : Plane → ℝ) (p : Plane) (ρ δ : ℝ) (L : ℝ≥0) : Prop :=
  ∃ (S : Bessel.Chart) (Λ Γ r θ : ℝ), S.Pair f g δ L Λ Γ ∧ S.ρ = ρ ∧
    r ∈ Ioo 0 (ρ/2) ∧ θ ∈ Ioo 0 (π/S.ν) ∧
    Expansion.modulus ρ (3*(L*π)) * r ≤ firstBound δ L / 2 ∧
    p = S.vertex + r • Bessel.ray (S.β + θ)

theorem PlanarPatch.bessel {f g : Plane → ℝ} {p : Plane} {ρ δ : ℝ} {L : ℝ≥0}
    (h : PlanarPatch f g p ρ δ L) : BesselPatch f g p ρ δ L := by
  obtain ⟨S,Λ,Γ,r,θ,hp,rfl,hr,ht,hm,rfl⟩ := h
  exact hp.patch hr ht hm

def PlanarValue (R : Body) (p : Plane) (f g : Plane → ℝ) (b : ℝ) : Prop :=
  (∃ (z : ℝ → Plane) (a c : ℝ), Tendsto z (𝓝[>] 0) (𝓝 p) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ interior R.pts) ∧
    c ≠ 0 ∧ b = a/c ∧ f (z 0) = 0 ∧ g (z 0) = 0 ∧
    HasDerivWithinAt (f ∘ z) a (Ioi 0) 0 ∧ HasDerivWithinAt (g ∘ z) c (Ioi 0) 0) ∨
  (∃ (S : Bessel.Chart) (Λ Γ δ θ : ℝ) (L : ℝ≥0), 0 < δ ∧ S.Pair f g δ L Λ Γ ∧
    θ ∈ Ioo 0 (π/S.ν) ∧ S.vertex = p ∧
    (∀ᶠ r in 𝓝[>] (0:ℝ), S.vertex + r • Bessel.ray (S.β + θ) ∈ interior R.pts) ∧
    b = S.amplitude f Λ / S.amplitude g Γ)

theorem PlanarValue.bessel {R : Body} {p : Plane} {f g : Plane → ℝ} {b : ℝ}
    (h : PlanarValue R p f g b) : BesselValue R p f g b := by
  rcases h with ⟨z,a,c,hz,hi,hs⟩ | ⟨S,Λ,Γ,δ,θ,L,hδ,hp,ht,rfl,hi,rfl⟩
  · exact ⟨z,hz,hi,Or.inl ⟨a,c,hs⟩⟩
  · exact hp.vertex hδ ht hi


variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}
    {g : ℕ → Boundary R → ℝ}

structure PlanarModes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  represents : ∀ i j, ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts →
    inclusion A ((F.spaces.pair i).outerMode j) p = u i j p
  nonzero : ∀ i, ∀ p ∈ interior (F.outer i).pts, u i 0 p ≠ 0
  smooth : ∀ i j, ∀ p ∈ interior (F.outer i).pts, DifferentiableAt ℝ (u i j) p
  patches : ∀ j, ∃ (ρ δ c : ℝ) (L : ℝ≥0), 0 < ρ ∧ 0 < δ ∧ 0 < c ∧
    ∀ i, ∀ p ∈ interior (F.outer i).pts,
      RegularChart (u i j) (u i 0) p c L ∨ PlanarPatch (u i j) (u i 0) p ρ δ L
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun i => u i j p) atTop (𝓝 (v j p))

def PlanarModes.bessel (M : PlanarModes F) : BesselModes F :=
  ⟨M.u,M.v,M.represents,M.nonzero,M.smooth,fun j => by
    obtain ⟨ρ,δ,c,L,hρ,hδ,hc,h⟩ := M.patches j
    exact ⟨ρ,δ,c,L,hρ,hδ,hc,fun i p hp => (h i p hp).imp_right PlanarPatch.bessel⟩,
    M.limit_nonzero,M.converges⟩

def PlanarData (F : Family A R P K) (g : ℕ → Boundary R → ℝ) : Prop :=
  ∃ (M : PlanarModes F) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
    ∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x)

theorem PlanarData.bessel (h : PlanarData F g) : BesselData F g := by
  obtain ⟨M,b,hr,hb⟩ := h
  exact ⟨M.bessel,b,hr,fun j x => (hb j x).bessel⟩

end Dirichlet
open Dirichlet

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def PlanarInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      PlanarData S.family g ∧
      (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
      PlanarArc (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem PlanarInputs.bessel {hn : 3 ≤ n} {hR : Regular n R}
    (h : PlanarInputs hn hR U g q) : BesselInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,hi,hf,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,hi.bessel,hf,ha.bessel⟩

theorem PlanarInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : PlanarInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.bessel.hinge he hq

end Polygon.Capacity
