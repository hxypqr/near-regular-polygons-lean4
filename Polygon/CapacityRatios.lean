import Polygon.CapacityLipOperator
import Polygon.CapacityConcreteEdge

/-! The quotient input only mentions scalar representatives, uniform
convergence and Lipschitz constants. The operator and its derivative
are constructed from this data. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter MeasureTheory Set Topology OrbitMark
open scoped NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} [CompactSpace A.pts]

structure Ratios (F : Family A R P K) (D : Factory A) (f : ℕ → C(A.pts,ℝ)) where
  ratio : ℕ → ℕ → C(A.pts,ℝ)
  size : ℕ → ℕ → ℝ≥0
  lip : ∀ i j, LipschitzWith (size i j) (ratio i j)
  uniform : ∀ j, ∃ M : ℝ, ∀ᶠ i in atTop, (size i j : ℝ) ≤ M
  mode : ∀ i j, ∀ᵐ p ∂volume,
    inclusion A ((F.spaces.pair i).outerMode j) p =
      ratio i j (D.e p) * inclusion A ((F.spaces.pair i).outerMode 0) p
  converges : ∀ j, Tendsto (fun i => ratio i j) atTop (𝓝 (f j))

theorem Ratios.moving {F : Family A R P K} {D : Factory A} {f : ℕ → C(A.pts,ℝ)}
    (q : Ratios F D f) : Nonempty (Moving (C := F.spaces.data) D.calculus f) := by
  choose T B hb he hp hd using fun i j => lip_operator D (q.lip i j)
  refine ⟨⟨fun t i _ hw => D.stable t (K := aligned (K i) R) hw,
    q.ratio,T,B,?_,fun i j => hp i j _ (F.k i).inside,hd,?_,q.converges⟩⟩
  · intro i j
    apply inclusion_injective A
    apply Lp.ext
    filter_upwards [he i j ((F.spaces.pair i).outerMode 0),q.mode i j] with x hx hy
    exact hx.trans hy.symm
  intro j
  obtain ⟨M,hM⟩ := q.uniform j
  exact ⟨M,hM.mono fun i hi => (hb i j).trans hi⟩

end Polygon.Capacity.Dirichlet
