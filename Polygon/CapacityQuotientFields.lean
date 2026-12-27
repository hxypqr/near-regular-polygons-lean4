import Polygon.CapacityDomainFamily
import Polygon.CapacityFactory

/-! The quotient extensions can be supplied as genuine scalar
fields with bounded measurable gradients. The Leibniz rule only
needs to hold almost everywhere in the plane. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter MeasureTheory OrbitMark
open scoped Topology

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} [CompactSpace A.pts]

structure Quotients (F : Family A R P K) (D : Factory A) (f : ℕ → C(A.pts,ℝ)) where
  ratio : ℕ → ℕ → C(A.pts,ℝ)
  op : ℕ → ℕ → space A →ₗ[ℝ] space A
  field : ℕ → ℕ → Plane → Plane
  measurable : ∀ i j, Measurable (field i j)
  size : ℕ → ℕ → ℝ
  nonneg : ∀ i j, 0 ≤ size i j
  bound : ∀ i j p, ‖field i j p‖ ≤ size i j
  uniform : ∀ j, ∃ M : ℝ, ∀ᶠ i in atTop, size i j ≤ M
  mode : ∀ i j, op i j ((F.spaces.pair i).outerMode 0) = (F.spaces.pair i).outerMode j
  inner : ∀ i j, ∀ w ∈ domain A (aligned (K i) R), op i j w ∈ domain A (aligned (K i) R)
  gradient : ∀ i j (w : space A), ∀ᵐ p ∂volume,
    (op i j w).val p = ratio i j (D.e p) • w.val p + inclusion A w p • field i j p
  converges : ∀ j, Tendsto (fun i => ratio i j) atTop (𝓝 (f j))

theorem Quotients.moving {F : Family A R P K} {D : Factory A} {f : ℕ → C(A.pts,ℝ)}
    (q : Quotients F D f) : Nonempty (Moving (C := F.spaces.data) D.calculus f) := by
  have h (i j : ℕ) := vector_mul (q.measurable i j) (q.nonneg i j) (q.bound i j)
  choose B hb he using h
  refine ⟨⟨?_,q.ratio,q.op,B,q.mode,q.inner,?_,?_,q.converges⟩⟩
  · exact fun t i _ hw => D.stable t (K := aligned (K i) R) hw
  · intro i j w
    change (q.op i j w).val = D.T (q.ratio i j) w.val + B i j (inclusion A w)
    apply Lp.ext
    filter_upwards [q.gradient i j w,D.pointwise (q.ratio i j) w.val,he i j (inclusion A w),
      Lp.coeFn_add (D.T (q.ratio i j) w.val) (B i j (inclusion A w))] with p h₁ h₂ h₃ h₄
    rw [h₄,Pi.add_apply,h₁,h₂,h₃]
  intro j
  obtain ⟨M,hM⟩ := q.uniform j
  exact ⟨M,hM.mono fun i hi => (hb i j).trans hi⟩

end Polygon.Capacity.Dirichlet
