import Polygon.StrictGreen
import Polygon.CapacityEnergyModes

/-! A Dirichlet pair is determined by its scalar component. The
proof uses only Green's formula and approximation within the paired
Sobolev space. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter
open scoped RealInnerProductSpace

lemma gradient_zero {P : Body} {z : Strict.Pair}
    (hz : z ∈ Strict.H0 P) (h : z.1 = 0) : z.2 = 0 := by
  have hc : IsClosed {w : Strict.Pair | ⟪z.2,w.2⟫ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have he : ⟪z.2,z.2⟫ = 0 := by
    refine closure_minimal (s := (Strict.tests P : Set Strict.Pair)) ?_ hc hz
    rintro _ ⟨u,hu,_,rfl⟩
    change ⟪z.2,(Strict.pair hu).2⟫ = 0
    rw [Strict.green hz hu,h,inner_zero_left,neg_zero]
  exact inner_self_eq_zero.mp he

theorem inclusion_injective (A : Body) : Function.Injective (inclusion A) := by
  intro u v h
  have hs : inclusion A (u-v) = 0 := by rw [map_sub,h,sub_self]
  have hg : (u-v).val = 0 := gradient_zero (pair_mem (u-v)) hs
  exact sub_eq_zero.mp (Subtype.ext hg)

end Polygon.Capacity.Dirichlet
