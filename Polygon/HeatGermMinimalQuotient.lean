import Polygon.HeatGermMinimalWords

/-! # Intrinsic dimension of the indecomposable quotient

On the ideal of invariant polynomials vanishing at zero, the projection
onto the linear part in generator coordinates is onto and has kernel
exactly the square of the ideal.
-/

noncomputable section
namespace Polygon.HeatSample
open Filter Topology OrbitMark OrbitFactor OrbitMetric

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

theorem augmentation_square_le (n : ℕ) [NeZero n] :
    augmentation n * augmentation n ≤ augmentation n := by
  refine Submodule.mul_le.mpr ?_
  rintro f ⟨hf,hi,hz⟩ g ⟨hg,hj,_⟩
  exact ⟨(polys _).mul_mem hf hg,fun a x => by simp only [Pi.mul_apply,hi,hj],
    by rw [Pi.mul_apply,hz,zero_mul]⟩

/-- The square of the augmentation ideal, regarded as a subspace of it. -/
def decomposable (n : ℕ) [NeZero n] : Submodule ℝ (augmentation n) :=
  ((augmentation n) * (augmentation n)).comap (augmentation n).subtype

abbrev Indecomposables (n : ℕ) [NeZero n] := ↥(augmentation n) ⧸ decomposable n

private def linearPart (A : Invariants n ι) : Row ι →ₗ[ℝ] (space n → ℝ) where
  toFun L x := L (coords A.p x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem linearPart_mem (A : Invariants n ι) (L : Row ι) :
    linearPart A L ∈ augmentation n := by
  classical
  have he : linearPart A L = ∑ i, L (Pi.single i 1) • (fun x => coords A.p x i) := by
    ext x
    simp only [linearPart,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    exact row_expansion L _
  rw [he,←words_one A]
  exact (words A 1).sum_mem fun i _ => (words A 1).smul_mem _ (coord_word A i)

theorem projection_residue (A : Invariants n ι) {f : space n → ℝ}
    (hf : f ∈ augmentation n) :
    f - (fun x => A.projection.project f (coords A.p x)) ∈ augmentation n * augmentation n := by
  change f - linearPart A (A.projection.project f) ∈ _
  rw [←words_one A] at hf
  rw [←words_two A]
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ h k =>
    rw [map_add,map_add,add_sub_add_comm]
    exact (words A 2).add_mem h k
  | smul c f _ h =>
    rw [map_smul,map_smul,←smul_sub]
    exact (words A 2).smul_mem c h
  | mem f hf =>
    obtain ⟨m,hm,u,rfl⟩ := hf
    rcases m with _|(_|m)
    · omega
    · simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
      let L : Row ι := ContinuousLinearMap.proj (u 0)
      change linearPart A L - linearPart A (A.projection.project
        (fun x => L (coords A.p x))) ∈ _
      rw [A.projection.linear,sub_self]
      exact (words _ _).zero_mem
    rw [A.projection.products _ (by omega),map_zero,sub_zero]
    exact Submodule.subset_span ⟨m+2,by omega,u,rfl⟩

theorem project_augmentation_kernel (A : Invariants n ι) :
    LinearMap.ker (A.projection.project.comp (augmentation n).subtype) = decomposable n := by
  ext f
  change A.projection.project (f : space n → ℝ) = 0 ↔
    (f : space n → ℝ) ∈ augmentation n * augmentation n
  constructor
  · intro hz
    have he := projection_residue A f.property
    change (f : space n → ℝ) - linearPart A (A.projection.project f) ∈ _ at he
    rwa [hz,map_zero,sub_zero] at he
  rw [←words_two A]
  generalize (f : space n → ℝ) = g
  intro hf
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m,hm,u,rfl⟩ := h
    exact A.projection.products m hm u
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,zero_add]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]

/-- Every choice of homogeneous generators with a projection identifies the
same intrinsic quotient with its space of rows. -/
def indecomposable_equiv (A : Invariants n ι) : Indecomposables n ≃ₗ[ℝ] Row ι := by
  unfold Indecomposables
  rw [←project_augmentation_kernel A]
  apply LinearMap.quotKerEquivOfSurjective
  intro L
  exact ⟨⟨linearPart A L,linearPart_mem A L⟩,A.projection.linear L⟩

theorem indecomposable_finite (hn : 3 ≤ n) :
    FiniteDimensional ℝ (Indecomposables n) :=
  (indecomposable_equiv (Dihedral.invariants hn)).symm.finiteDimensional

theorem indecomposable_dimension (A : Invariants n ι) :
    Module.finrank ℝ (Indecomposables n) = Fintype.card ι :=
  (indecomposable_equiv A).finrank_eq.trans Tri.row_card

end Polygon.HeatSample
