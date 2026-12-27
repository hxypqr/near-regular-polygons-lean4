import Polygon.CapacityExistence
import Polygon.CapacityOrientation
import Polygon.CapacityDomainFamily
import Polygon.OrbitFactorBody

/-! Construct the Dirichlet families after placing both bodies in
the same frame. Only containment, convergence and the zero extension
property are supplied at this stage. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open OrbitMark

variable {A R : Body}

theorem placed_basis {P K : Body} (h : P.pts ⊆ A.pts) (hc : Congruent K P) :
    Nonempty (Basis A P K) := by
  obtain ⟨B⟩ := basis h
  refine ⟨⟨h,B.b,?_⟩⟩
  rw [OrbitFactor.eigen_congr hc]
  exact B.weak

def placed (R : Body) (P K : ℕ → Body) (i : ℕ) := place (P i) (optimal (K i) R)

structure Setting (A R : Body) (P K : ℕ → Body) : Prop where
  container : R.pts ⊆ A.pts
  inside : ∀ i, (placed R P K i).pts ⊆ A.pts
  enclosing : ∀ i, (K i).pts ⊆ (P i).pts
  near_outer : Near (placed R P K) R
  near_inner : Approaches K R
  supported : Supported A R

variable {P K : ℕ → Body}

lemma Setting.nested (S : Setting A R P K) (i : ℕ) :
    (aligned (K i) R).pts ⊆ (placed R P K i).pts := Set.image_mono (S.enclosing i)

def Setting.family (S : Setting A R P K) : Family A R P K where
  container := S.container
  outer := placed R P K
  enclosing := S.nested
  near_outer := S.near_outer
  near_inner := S.near_inner
  q := fun i => Basis.orient <| Classical.choice (placed_basis (K := P i) (S.inside i) ⟨optimal (K i) R,rfl⟩)
  k := fun i => Classical.choice (placed_basis (K := K i)
    ((S.nested i).trans (S.inside i)) ⟨optimal (K i) R,rfl⟩)
  supported := S.supported

theorem Setting.mean_nonneg (S : Setting A R P K) (i : ℕ) :
    0 ≤ (S.family.q i).mean :=
  Basis.orient_mean _

end Polygon.Capacity.Dirichlet
