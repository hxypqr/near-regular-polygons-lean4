import Polygon.CapacityModeBlock
import Polygon.CapacityOrientedFamily
import Polygon.CapacityModeLimit
import Polygon.CapacityContactSetting

/-! # A common orthonormal limiting system, including all multiplicities -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set
open scoped Topology RealInnerProductSpace
attribute [local instance] separable
variable {A R : Body} {P K : ℕ → Body}

lemma Family.mass_orth (F : Family A R P K) (i : ℕ) :
    Orthonormal ℝ (fun j => (F.weakMode i j).1) := by
  have he : (fun j => (F.weakMode i j).1) = (F.q i).modes.u := by
    funext j
    exact F.weakMode_eq i j
  rw [he]
  exact Modes.orthonormal _

def Family.HasLimit (F : Family A R P K) (M : LimitModes R) : Prop :=
  ∀ j, Tendsto (fun i => (F.weakMode i j).1) atTop (𝓝 (M.z j).1)

theorem Setting.limiting_basis (T : Setting A R P K) (h : Approaches P R) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (M : LimitModes R), (T.subseq hψ).family.HasLimit M := by
  obtain ⟨ψ,v,hψ,hv⟩ := T.family.mass_subsequence h
  choose z he hm hw using fun j => T.family.weak_limit h hψ (hv j)
  have ho : Orthonormal ℝ (fun j => (z j).1) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simp only [he]
    refine tendsto_nhds_unique ((hv i).inner (hv j)) ?_
    exact (tendsto_const_nhds (x := if i = j then (1:ℝ) else 0)).congr'
      (Eventually.of_forall fun k => (orthonormal_iff_ite.mp (T.family.mass_orth (ψ k)) i j).symm)
  refine ⟨ψ,hψ,⟨z,hm,hw,ho⟩,fun j => ?_⟩
  change Tendsto (fun i => (T.family.weakMode (ψ i) j).1) atTop (𝓝 (z j).1)
  rw [he]
  exact hv j

end Polygon.Capacity.Dirichlet
