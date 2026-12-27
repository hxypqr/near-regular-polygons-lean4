import Polygon.CapacityStrictGradient
import Polygon.CapacityWeakProduct
import Polygon.SimpleEnergyTrial

/-! The support criterion for an ambient Sobolev pair whose scalar
component vanishes outside a compact subset of the interior. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set

theorem supported_compact {A K : Body} {S : Set Plane} (hs : IsCompact S)
    (hi : S ⊆ interior K.pts) (w : space A)
    (hw : ∀ᵐ p ∂volume, p ∉ S → inclusion A w p = 0) : realize A w ∈ Strict.H0 K := by
  obtain ⟨η,hη,hηs,hηe⟩ := Strict.SimpleEnergy.cutoff hs hi
  obtain ⟨M⟩ := multiplier hη
  have he : M.mult hη A w = w := by
    apply inclusion_injective
    have hf := congrArg Prod.fst (M.mult_pair hη w)
    change inclusion A _ = M.scalar (inclusion A w) at hf
    rw [hf]
    apply Lp.ext
    filter_upwards [M.scalar_eq (inclusion A w),hw] with x hx hz
    rw [hx]
    by_cases h : x ∈ S
    · rw [(hηe x h).1,one_mul]
    rw [hz h,mul_zero]
  rw [← he,M.mult_pair]
  exact M.maps hη (inter_subset_left.trans hηs) (pair_mem w)

end Polygon.Capacity.Dirichlet
