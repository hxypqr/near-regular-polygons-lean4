import Polygon.OrbitTriangleDimensionSlice

/-! # The triangular invariant ring

In the centered radial chart the invariant functions are exactly the
symmetric polynomials. The elementary symmetric functions therefore
parametrize the whole invariant algebra freely.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Tri
open OrbitMark OrbitMetric MvPolynomial Finset

abbrev Poly := MvPolynomial (Fin 3) ℝ

def liftPoly : Poly →ₐ[ℝ] (↥(space 3) → ℝ) :=
  aeval (fun i x => chart.symm x i)

theorem liftPoly_apply (P : Poly) (x : space 3) :
    liftPoly P x = eval (chart.symm x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [liftPoly,aeval_C,eval_C]
    rfl
  | add f g hf hg => rw [map_add,Pi.add_apply,hf,hg,map_add]
  | mul_X f i hf => rw [map_mul,Pi.mul_apply,hf,map_mul,eval_X,liftPoly,aeval_X]

theorem liftPoly_injective : Function.Injective liftPoly := by
  intro f g e
  apply MvPolynomial.funext
  intro x
  simpa only [liftPoly_apply,chart.symm_apply_apply] using congrFun e (chart x)

theorem liftPoly_polys (P : Poly) : liftPoly P ∈ polys ↥(space 3) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [liftPoly,aeval_C]
    exact (polys _).algebraMap_mem _
  | add f g hf hg => rw [map_add]; exact (polys _).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    refine (polys _).mul_mem hf ?_
    rw [liftPoly,aeval_X]
    exact Algebra.subset_adjoin ⟨(LinearMap.proj i).comp chart.symm.toLinearMap,rfl⟩

theorem liftPoly_surj : polys ↥(space 3) ≤ liftPoly.range := by
  apply Algebra.adjoin_le
  rintro _ ⟨L,rfl⟩
  refine ⟨∑ i, X i * C (L (chart (Pi.single i 1))),?_⟩
  funext x
  change liftPoly (∑ i, X i * C (L (chart (Pi.single i 1)))) x = L x
  rw [liftPoly_apply,map_sum]
  simp only [map_mul,eval_X,eval_C]
  have hr : ∑ i, chart.symm x i • Pi.single i (1 : ℝ) = chart.symm x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul,chart.apply_symm_apply] using
    congrArg (fun v => L (chart v)) hr

theorem liftPoly_symmetric (P : Poly) :
    (∀ g x, liftPoly P (action 3 g x) = liftPoly P x) ↔ P.IsSymmetric := by
  have eq (g : DihedralGroup 3) (y : Fin 3 → ℝ) :
      liftPoly P (action 3 g (chart y)) = eval y (rename (perm g).symm P) := by
    rw [← chart_action,liftPoly_apply,chart.symm_apply_apply,eval_rename]
  constructor
  · intro h σ
    obtain ⟨g,he⟩ := perm_surjective σ.symm
    apply MvPolynomial.funext
    intro y
    simpa only [he,Equiv.symm_symm,h,liftPoly_apply,chart.symm_apply_apply] using (eq g y).symm
  · intro h g x
    obtain ⟨y,rfl⟩ := chart.surjective x
    rw [eq,h _,liftPoly_apply,chart.symm_apply_apply]

def elementary := esymmAlgEquiv (Fin 3) ℝ (Fintype.card_fin 3)

def symLift : Poly →ₐ[ℝ] (↥(space 3) → ℝ) :=
  liftPoly.comp ((symmetricSubalgebra (Fin 3) ℝ).val.comp elementary.toAlgHom)

theorem symLift_injective : Function.Injective symLift := by
  intro f g e
  exact elementary.injective (Subtype.ext (liftPoly_injective e))

theorem symLift_iff (f : ↥(space 3) → ℝ) :
    f ∈ symLift.range ↔ f ∈ polys ↥(space 3) ∧ ∀ g x, f (action 3 g x) = f x := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨liftPoly_polys (elementary P),
      (liftPoly_symmetric _).mpr ((mem_symmetricSubalgebra _).mp (elementary P).property)⟩
  · rintro ⟨hf,hi⟩
    obtain ⟨P,rfl⟩ := liftPoly_surj hf
    have hP := (mem_symmetricSubalgebra _).mpr ((liftPoly_symmetric P).mp hi)
    obtain ⟨Q,hQ⟩ := elementary.surjective ⟨P,hP⟩
    refine ⟨Q,?_⟩
    change liftPoly (elementary Q).val = liftPoly P
    rw [hQ]

theorem adjoin_eq {ι : Type} [Fintype ι] (A : Invariants 3 ι) :
    Algebra.adjoin ℝ (Set.range A.p) = symLift.range := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact (symLift_iff _).mpr ⟨A.generates.1 i,A.invariant i⟩
  · intro f hf
    obtain ⟨hp,hi⟩ := (symLift_iff f).mp hf
    exact A.generates.2 _ hp hi

end OrbitFactor.Tri
end Polygon
