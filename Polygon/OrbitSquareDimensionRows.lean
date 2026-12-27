import Polygon.OrbitSquareDimension
import Polygon.SquareRank

/-! # Coordinates of rows on the marked square

Using the seven generators in the diagonal-axis chart gives an explicit
linear equivalence with the row space of any invariant presentation.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad
open Module Finset

variable {ι : Type} [Fintype ι] (A : Invariants 4 ι)

def combine : Square.Row →ₗ[ℝ] Row ι where
  toFun r := ∑ i, r i • A.projection.project (generators i)
  map_add' r s := by simp [add_smul,sum_add_distrib]
  map_smul' c r := by simp [mul_smul,smul_sum]

lemma combine_single (i : Fin 7) :
    combine A (Pi.single i 1) = A.projection.project (generators i) := by
  simp [combine,Pi.single_apply]

lemma combine_range (f : Slice → ℝ) (hf : f ∈ Algebra.adjoin ℝ (Set.range A.p)) :
    A.projection.project f ∈ LinearMap.range (combine A) := by
  let S := LinearMap.range (combine A)
  rw [adjoin_eq A] at hf
  induction hf using Algebra.adjoin_induction with
  | mem _ hg =>
    obtain ⟨i,rfl⟩ := hg
    exact ⟨_,combine_single A i⟩
  | algebraMap r =>
    change A.projection.project (fun _ => r) ∈ S
    rw [A.projection.constant]
    exact S.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul a b h1 h2 ha hb =>
    rw [Tri.projected_mul A.projection ((adjoin_eq A).symm ▸ h1) ((adjoin_eq A).symm ▸ h2)]
    exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)

lemma combine_surjective : Function.Surjective (combine A) := by
  classical
  intro L
  rw [← A.projection.linear L]
  apply combine_range
  rw [← Tri.adjoin_centered]
  have e : (fun x => L (coords A.p x)) =
      ∑ i, L (Pi.single i 1) • Tri.centeredGen A.p i := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact row_expansion L _
  rw [e]
  apply Subalgebra.sum_mem
  intro i _
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

def rowEquiv : Square.Row ≃ₗ[ℝ] Row ι :=
  LinearEquiv.ofBijective (combine A) ⟨
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [A.square_dimension]; simp [Square.Row])).mpr (combine_surjective A),
    combine_surjective A⟩

theorem rowEquiv_apply (r : Square.Row) :
    rowEquiv A r = ∑ i, r i • A.projection.project (generators i) := rfl

theorem rowEquiv_single (i : Fin 7) :
    rowEquiv A (Pi.single i 1) = A.projection.project (generators i) :=
  combine_single A i

end OrbitFactor.Quad
end Polygon
