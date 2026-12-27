import Polygon.CapacityZero
import Polygon.CapacityExterior

/-! Realize the gradient fields as elements of the whole-plane L²
space. Membership of the inner form domain in Strict.H0 gives the
exterior zero condition used for all the projections. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Set Side
open scoped Topology ENNReal

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {ι : V →L[ℝ] Strict.Scalar} {x y : ℕ → ℝ}
    {P : Pair Strict.Scalar V x y} {D : Calculus ι Ω Strict.Vector} {K : Body}

def Calculus.field (D : Calculus ι Ω Strict.Vector) (v : V) : Plane → Plane := D.grad v

def InnerDomain (D : Calculus ι Ω Strict.Vector)
    (P : Pair Strict.Scalar V x y) (K : Body) : Prop :=
  ∀ v ∈ P.K, (ι v,D.grad v) ∈ Strict.H0 K

theorem InnerDomain.zero (h : InnerDomain D P K) : ZeroExtension P D.field K := by
  intro v hv
  filter_upwards [Strict.vanish_grad (h v hv)] with p hp
  exact fun hn => hp (fun hi => hn (interior_subset hi))

theorem Calculus.field_sub (D : Calculus ι Ω Strict.Vector) (u v : V) :
    ∀ᵐ p ∂volume, D.field (u-v) p = D.field u p - D.field v p := by
  unfold field
  rw [map_sub]
  exact Lp.coeFn_sub _ _

def ActsPointwise (D : Calculus ι Ω Strict.Vector) (e : Plane → Ω) : Prop :=
  ∀ t : D.smooth, ∀ v : V, ∀ᵐ p ∂volume,
    D.scalar t.val (D.grad v) p = t.val (e p) • D.grad v p

end Polygon.Capacity
