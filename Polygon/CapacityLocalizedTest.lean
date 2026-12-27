import Polygon.CapacityRestriction
import Polygon.CapacitySupported

/-! Build the interior variational test by subtracting a scalar
lifting of the exterior data. No test pair or weak product identity
is supplied. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side OrbitMark
open scoped Topology NNReal RealInnerProductSpace

variable {A K Q : Body} [CompactSpace A.pts]

omit [CompactSpace A.pts] in
lemma scalar_exterior {w z : space A} (h : z - w ∈ domain A K) :
    ∀ᵐ p ∂volume, p ∉ K.pts → inclusion A w p = inclusion A z p := by
  have hz : (inclusion A (z-w),(z-w).val) ∈ Strict.H0 K := h
  filter_upwards [Strict.vanish hz,Lp.coeFn_sub (inclusion A z) (inclusion A w)]
    with x hx hx' hK
  have he : inclusion A (z-w) x = 0 := hx (fun hi => hK (interior_subset hi))
  rw [map_sub,hx',Pi.sub_apply] at he
  exact (sub_eq_zero.mp he).symm

lemma difference_inside (hK : K.pts ⊆ A.pts) (D : Factory A) {u : C(A.pts,ℝ)}
    {w z v l : space A} (hw : z - w ∈ domain A K)
    (hv : ∀ᵐ p ∂volume, inclusion A v p = (u^2) (D.e p) * inclusion A w p)
    (hl : ∀ᵐ p ∂volume, p ∉ K.pts →
      inclusion A l p = (u (D.e p))^2 * inclusion A z p) :
    v-l ∈ domain A K := by
  apply supported hK
  filter_upwards [scalar_exterior hw,hv,hl,Lp.coeFn_sub (inclusion A v) (inclusion A l)]
    with x hx hy hz ht hi
  rw [map_sub,ht,Pi.sub_apply,hy,hz hi,hx hi,ContinuousMap.pow_apply,sub_self]

end Polygon.Capacity.Dirichlet
