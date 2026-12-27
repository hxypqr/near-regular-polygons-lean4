import Polygon.OrbitWordParamImplicit
import Polygon.OrbitWordParamSmoothCharts

/-! # Construction of the compact family from a forward coordinate map -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff SchwartzMap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A continuous choice of inverse branch suffices. All sensitivity estimates
for that branch follow from the forward differential and the inverse identity. -/
def SmoothCharts.ofForward (P : Set X) (K : Set (V m)) (hP : IsCompact P) (hK : IsCompact K)
    (U : X → Set (V m)) (f g : X → V m → V m) (a : X → V m → ℂ)
    (hi : ∀ x ∈ P, ∀ y ∈ K, ∀ᶠ z in 𝓝 (x,y), z.2 ∈ U z.1)
    (hs : ∀ x ∈ P, ∀ᶠ t in 𝓝 x, ∀ y ∈ U t, a t (g t y) ≠ 0 → y ∈ K)
    (hf : ∀ x ∈ P, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (x,g x y))
    (hd : ∀ x ∈ P, ∀ y ∈ K, (fderiv ℝ (f x) (g x y)).det ≠ 0)
    (hg : ∀ x ∈ P, ∀ y ∈ K, ContinuousAt (Function.uncurry g) (x,y))
    (he : ∀ x ∈ P, ∀ᶠ t in 𝓝 x, ∀ y ∈ U t, f t (g t y) = y)
    (ha : ∀ x ∈ P, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry a) (x,g x y)) :
    SmoothCharts m := by
  have hu (x) (hx : x ∈ P) (y) (hy : y ∈ K) :
      ContDiffAt ℝ ∞ (Function.uncurry g) (x,y) ∧ (fderiv ℝ (g x) y).det ≠ 0 := by
    refine inverse_smooth (hf x hx y hy) (hd x hx y hy) (hg x hx y hy) ?_
    have ht : Tendsto Prod.fst (𝓝 ((x,y) : X × V m)) (𝓝 x) := continuous_fst.continuousAt
    filter_upwards [ht.eventually (he x hx),hi x hx y hy] with z hz hz'
    exact hz z.2 hz'
  exact {
    X := X
    P := P
    K := K
    compact := hP
    bounded := hK
    U := U
    g := g
    a := a
    inner := hi
    support := hs
    inverse := fun x hx y hy => (hu x hx y hy).1
    regular := fun x hx y hy => (hu x hx y hy).2
    amplitude := ha
  }

end Polygon.Transfer.NormalForm
