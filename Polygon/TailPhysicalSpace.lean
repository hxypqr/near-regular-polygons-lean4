import Polygon.CapacityExistence
import Polygon.TailMass

/-! # Fixed and moving real energy spaces

The same min-max definition is used for both domains. We work with
energy-normalized modes, and build the corresponding orthonormal
family in the ambient real mass space by rescaling the inclusion. -/
noncomputable section
namespace Polygon.Tail.Physical
open Capacity.Dirichlet
open scoped RealInnerProductSpace

abbrev H (K : Body) := ↥(domain K K)
abbrev M := Strict.Scalar
def embed (K : Body) : H K →L[ℝ] M := (inclusion K).comp (domain K K).subtypeL
def modes (K : Body) : Basis K K K := Classical.choice (basis (Set.Subset.refl _))
def b (K : Body) : HilbertBasis ℕ ℝ (H K) := (modes K).b
def e (K : Body) (i : ℕ) : M := Real.sqrt (eigen K i) • embed K (b K i)

lemma weak (K : Body) (i : ℕ) (v : H K) :
    ⟪b K i,v⟫ = eigen K i * ⟪embed K (b K i),embed K v⟫ :=
  (modes K).equation i v

lemma on_mass (K : Body) : Orthonormal ℝ (e K) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have h := weak K i (b K j)
  rw [orthonormal_iff_ite.mp (b K).orthonormal] at h
  unfold e
  rw [real_inner_smul_left,real_inner_smul_right]
  split
  · rename_i he
    subst j
    rw [← mul_assoc,Real.mul_self_sqrt (eigen_nonneg K i)]
    simpa using h.symm
  · rename_i hne
    rw [if_neg hne] at h
    rw [(mul_eq_zero.mp h.symm).resolve_left (Capacity.eigen_pos K i).ne',mul_zero,mul_zero]

lemma singular (K : Body) (i : ℕ) :
    embed K (b K i) = invRoot K i • e K i := by
  unfold e invRoot
  rw [inv_smul_smul₀ (Real.sqrt_pos.mpr (Capacity.eigen_pos K i)).ne']

def change (K P : Body) : H K ≃L[ℝ] H P :=
  ((b K).repr.trans (b P).repr.symm).toContinuousLinearEquiv

@[simp] lemma change_b (K P : Body) (i : ℕ) : change K P (b K i) = b P i := by
  change (b P).repr.symm ((b K).repr (b K i)) = _
  rw [HilbertBasis.repr_self,← (b P).repr_self i,LinearIsometryEquiv.symm_apply_apply]

end Polygon.Tail.Physical
