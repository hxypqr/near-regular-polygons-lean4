import Polygon.OrbitTriangleDimensionSymmetric
import Polygon.OrbitTriangleDimensionCompare

/-! # The triangular rank is three

The marked slice gives a polynomial algebra on three elementary
symmetric generators. Every system giving a projection to the quotient
by products has three rows, including the chosen dihedral system.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
namespace Tri
open Module MvPolynomial Finset

def gradient (P : Poly) : Fin 3 → ℝ := fun j => eval 0 (pderiv j P)

lemma gradient_X (i : Fin 3) : gradient (X i) = Pi.single i 1 := by
  ext j
  simp [gradient,pderiv_X,Pi.single_apply,eq_comm]

lemma gradient_mul (f g : Poly) :
    gradient (f*g) = eval 0 g • gradient f + eval 0 f • gradient g := by
  ext j
  simp only [gradient,pderiv_mul,map_add,map_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem lower {ι : Type} [Fintype ι] (P : ι → Poly)
    (h : ∀ i : Fin 3, X i ∈ Algebra.adjoin ℝ (Set.range P)) :
    3 ≤ Fintype.card ι := by
  let S := Submodule.span ℝ (Set.range (gradient ∘ P))
  have hs (Q : Poly) (hQ : Q ∈ Algebra.adjoin ℝ (Set.range P)) : gradient Q ∈ S := by
    induction hQ using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact Submodule.subset_span ⟨i,rfl⟩
    | algebraMap r =>
      change gradient (C r) ∈ S
      have hz : gradient (C r) = 0 := by ext j; simp [gradient]
      rw [hz]
      exact S.zero_mem
    | add a b _ _ ha hb =>
      have he : gradient (a+b) = gradient a + gradient b := by ext j; simp [gradient]
      rw [he]
      exact S.add_mem ha hb
    | mul _ _ _ _ ha hb =>
      rw [gradient_mul]
      exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)
  have hall (v : Fin 3 → ℝ) : v ∈ S := by
    have hv : ∑ i, v i • gradient (X i) = v := by
      ext j
      simp [gradient_X,Finset.sum_apply,Pi.single_apply]
    rw [← hv]
    exact Submodule.sum_mem S (fun i _ => S.smul_mem _ (hs _ (h i)))
  simpa using span_bound (gradient ∘ P) hall

variable {ι : Type} [Fintype ι]

theorem lower_of_generators (A : Invariants 3 ι) : 3 ≤ Fintype.card ι := by
  have hm (i : ι) : ∃ Q : Poly, symLift Q = A.p i := by
    have h : A.p i ∈ symLift.range := by
      rw [← adjoin_eq A]
      exact Algebra.subset_adjoin (Set.mem_range_self i)
    exact h
  choose P hP using hm
  have hEq : Set.range A.p = symLift '' Set.range P := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => (hP i).symm)
  apply lower P
  intro i
  have h : symLift (X i) ∈ symLift.range := ⟨X i,rfl⟩
  rw [← adjoin_eq A,hEq,Algebra.adjoin_image] at h
  obtain ⟨Q,hQ,e⟩ := h
  exact symLift_injective e ▸ hQ

theorem upper_of_generators (A : Invariants 3 ι) : finrank ℝ (Row ι) ≤ 3 := by
  let q : Fin 3 → ↥(OrbitMark.space 3) → ℝ := fun i => symLift (X i)
  have he : aeval q = symLift := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X q i
  have hs : Algebra.adjoin ℝ (Set.range A.p) = Algebra.adjoin ℝ (Set.range q) := by
    rw [adjoin_eq A,Algebra.adjoin_range_eq_range_aeval,he]
  exact (upper A.projection q hs).trans_eq (Fintype.card_fin 3)

end Tri
open Module

theorem Invariants.triangle_dimension {ι : Type} [Fintype ι] (A : Invariants 3 ι) :
    finrank ℝ (Row ι) = 3 := by
  exact le_antisymm (Tri.upper_of_generators A) ((Tri.lower_of_generators A).trans_eq Tri.row_card.symm)

theorem selected_triangle_dimension (hn : 3 ≤ 3) :
    finrank ℝ (Row (Dihedral.selected hn)) = 3 :=
  (Dihedral.invariants hn).triangle_dimension

end OrbitFactor
end Polygon
