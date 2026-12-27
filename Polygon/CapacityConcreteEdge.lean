import Polygon.CapacityBoundaryTransfer
import Polygon.CapacityQuotientFields
import Polygon.CapacitySobolevInputs

/-! Restrict the edge data to the real Dirichlet Hilbert space and
its canonical multiplication calculus. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {n : ℕ} {q : ℝ → ℝ}

def model (A : Body) [CompactSpace A.pts] : Factory A := Classical.choice (factory A)

def EdgeData (hn : 3 ≤ n) (hR : Regular n R) (S : Family A R P K)
    (F : Frames n R K) (q : ℝ → ℝ) : Prop :=
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      ∀ d ∈ Ioo (0:ℝ) ρ,
      let f := fun k => height (F.bodies i k)
      let E := fun k => (model A).e ∘ frame (F.c i k) (F.v i k)
      (∀ᶠ k in atTop, ∀ᵐ p ∂(volume.prod volume).restrict (Ioc a c ×ˢ Ioc (0:ℝ) d),
        ((S.spaces.pair k).outerMode 0).val (frame (F.c i k) (F.v i k) p) =
          X k p.1 p.2 • Side.turn (F.v i k) - Z k p.1 p.2 • F.v i k) ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ∉ Ioo a c, χ x = 0) →
        ∃ (t : C(A.pts,ℝ)) (u : ℕ → C(A.pts,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (boundaryMap S.container y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          LocalTest (C := S.spaces.data) (model A).calculus (model A).e u f (F.c i) (F.v i) (fun k => aligned (K k) R) a c d ∧
          ∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc 0 d, u k (E k p) = χ p.1

theorem EdgeData.sobolev {hn : 3 ≤ n} {hR : Regular n R} {S : Family A R P K} {F : Frames n R K}
    (h : EdgeData hn hR S F q) :
    SobolevPatches (C := S.spaces.data) hn hR F (model A).calculus (boundaryMap S.container) q := by
  refine ⟨(model A).e,(model A).meas,?_,(model A).acts,
    Eventually.of_forall (S.inner_domain (model A)),h⟩
  exact fun y => (model A).fixed (boundaryMap S.container y)

end Polygon.Capacity.Dirichlet
