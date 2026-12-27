import Polygon.CapacityDirections
import Polygon.CapacityRayleigh
import Polygon.CapacityMinmaxUpper
import Polygon.CapacityPairBasis

/-! Existence of a complete family of weak Dirichlet eigenpairs for
the original min-max eigenvalues of an arbitrary planar body. The
orthonormalization is in energy, before the scalar normalization used
by the resolvent. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Maximal Set

theorem eigen_eq {K : Body} {u : ℕ → space K} (h : Chain (inclusion K) u) (j : ℕ) :
    eigen K j = (‖inclusion K (u j)‖^2)⁻¹ := by
  apply le_antisymm _ (lower (h j) (h.positive (inclusion_injective K) j))
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  apply csInf_le (show BddBelow {a | admissible K j a} from ⟨0,fun _ h => admissible_nonneg h⟩)
  exact strict_admissible (h.strict (inclusion_injective K) hb)

theorem eigenpairs (K : Body) : Nonempty (Eigenpairs K K) := by
  obtain ⟨u,h⟩ := directions K
  refine ⟨⟨fun j => realize K (u j),fun j => pair_mem _,?_,?_,total_direction h⟩⟩
  · intro j
    rw [eigen_eq h j]
    exact weak_direction h j
  apply orthonormal_iff_ite.mpr
  intro i j
  exact orthonormal_iff_ite.mp h.orthonormal i j

theorem basis {A K : Body} (hK : K.pts ⊆ A.pts) : Nonempty (Basis A K K) :=
  (Classical.choice (eigenpairs K)).basis hK

end Polygon.Capacity.Dirichlet
