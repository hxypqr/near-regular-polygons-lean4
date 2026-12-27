import Polygon.OrbitDegree

/-! # The dimension of projected rows is intrinsic

On the invariant algebra the given projection is a derivation at zero.
Consequently any generating family spans the entire space of rows after
projection. In the other direction a polynomial algebra in d variables
requires at least d generators by the partial derivatives at the origin.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Tri
open Module Finset MvPolynomial

variable {V ι κ : Type} [NormedAddCommGroup V] [Fintype κ]
  {p : ι → V → ℝ}

def centeredGen (p : ι → V → ℝ) (i : ι) (x : V) := coords p x i

lemma centered_zero (i : ι) : centeredGen p i 0 = 0 := sub_self _

lemma adjoin_centered (p : ι → V → ℝ) :
    Algebra.adjoin ℝ (Set.range (centeredGen p)) = Algebra.adjoin ℝ (Set.range p) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact (Algebra.adjoin ℝ (Set.range p)).sub_mem
      (Algebra.subset_adjoin (Set.mem_range_self i))
      ((Algebra.adjoin ℝ (Set.range p)).algebraMap_mem (p i 0))
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    have he : p i = centeredGen p i + algebraMap ℝ (V → ℝ) (p i 0) := by
      funext x
      exact (sub_add_cancel (p i x) (p i 0)).symm
    rw [he]
    exact (Algebra.adjoin ℝ (Set.range (centeredGen p))).add_mem
      (Algebra.subset_adjoin (Set.mem_range_self i))
      ((Algebra.adjoin ℝ (Set.range (centeredGen p))).algebraMap_mem _)

def word (p : ι → V → ℝ) {m : ℕ} (u : Fin m → ι) (x : V) := ∏ j, coords p x (u j)

lemma word_cons {m : ℕ} (i : ι) (u : Fin m → ι) :
    word p (Fin.cons i u : Fin (m+1) → ι) = centeredGen p i * word p u := by
  funext x
  simp only [word,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.mul_apply,centeredGen]

variable [Fintype ι]

lemma projected_word (J : Projection p) {g : V → ℝ}
    (hg : g ∈ Algebra.adjoin ℝ (Set.range p)) :
    ∀ m : ℕ, 1 ≤ m → ∀ u : Fin m → ι,
      J.project (g * word p u) = g 0 • J.project (word p u) := by
  rw [← adjoin_centered,Algebra.adjoin_range_eq_range_aeval] at hg
  obtain ⟨P,hP⟩ := hg
  change aeval (centeredGen p) P = g at hP
  subst g
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro m _ u
    rw [aeval_C]
    exact map_smul J.project a (word p u)
  | add f h hf hh =>
    intro m hm u
    rw [map_add,add_mul,map_add,hf m hm u,hh m hm u,Pi.add_apply,add_smul]
  | mul_X f i hf =>
    intro m hm u
    rw [map_mul (aeval (centeredGen p)),aeval_X,mul_assoc,← word_cons,hf _ (by omega),Pi.mul_apply,centered_zero,
      mul_zero,zero_smul]
    exact (congrArg (fun z => aeval (centeredGen p) f 0 • z)
      (J.products (m+1) (by omega) (Fin.cons i u))).trans (smul_zero _)

lemma projected_gen (J : Projection p) {g : V → ℝ}
    (hg : g ∈ Algebra.adjoin ℝ (Set.range p)) (i : ι) :
    J.project (g * centeredGen p i) = g 0 • J.project (centeredGen p i) := by
  have h := projected_word J hg 1 le_rfl (fun _ => i)
  rw [show word p (fun _ : Fin 1 => i) = centeredGen p i from
    funext (fun x => by simp [word,centeredGen])] at h
  exact h

theorem projected_mul (J : Projection p) {f g : V → ℝ}
    (hf : f ∈ Algebra.adjoin ℝ (Set.range p))
    (hg : g ∈ Algebra.adjoin ℝ (Set.range p)) :
    J.project (f*g) = f 0 • J.project g + g 0 • J.project f := by
  have hm (P : MvPolynomial ι ℝ) :
      aeval (centeredGen p) P ∈ Algebra.adjoin ℝ (Set.range p) := by
    rw [← adjoin_centered,Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P,rfl⟩
  rw [← adjoin_centered,Algebra.adjoin_range_eq_range_aeval] at hg
  obtain ⟨P,hP⟩ := hg
  change aeval (centeredGen p) P = g at hP
  subst g
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,mul_comm]
    change J.project (a • f) = f 0 • J.project (fun _ => a) + a • J.project f
    rw [J.constant,smul_zero,zero_add,map_smul]
  | add a b ha hb =>
    rw [map_add,mul_add,map_add,map_add,ha,hb,Pi.add_apply,smul_add,add_smul]
    abel
  | mul_X a i _ =>
    rw [map_mul (aeval (centeredGen p)),aeval_X,← mul_assoc,projected_gen J ((Algebra.adjoin _ _).mul_mem hf (hm a)),
      projected_gen J (hm a),Pi.mul_apply,Pi.mul_apply,centered_zero,mul_zero,zero_smul,
      add_zero,mul_smul]

lemma span_bound {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (b : κ → U) (h : ∀ v : U, v ∈ Submodule.span ℝ (Set.range b)) :
    finrank ℝ U ≤ Fintype.card κ := by
  have he : Submodule.span ℝ (Set.range b) = ⊤ := top_unique (fun x _ => h x)
  have hl : finrank ℝ ↥(Submodule.span ℝ (Set.range b)) ≤ Fintype.card κ :=
    finrank_range_le_card b
  rwa [he,finrank_top] at hl

theorem upper (J : Projection p) (q : κ → V → ℝ)
    (he : Algebra.adjoin ℝ (Set.range p) = Algebra.adjoin ℝ (Set.range q)) :
    finrank ℝ (Row ι) ≤ Fintype.card κ := by
  classical
  let S := Submodule.span ℝ (Set.range (J.project ∘ q))
  have h (f : V → ℝ) (hf : f ∈ Algebra.adjoin ℝ (Set.range q)) : J.project f ∈ S := by
    induction hf using Algebra.adjoin_induction with
    | mem _ hg =>
      obtain ⟨i,rfl⟩ := hg
      exact Submodule.subset_span ⟨i,rfl⟩
    | algebraMap r =>
      change J.project (fun _ => r) ∈ S
      rw [J.constant]
      exact S.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul a b h1 h2 ha hb =>
      rw [projected_mul J (he.symm ▸ h1) (he.symm ▸ h2)]
      exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)
  apply span_bound (J.project ∘ q)
  intro L
  rw [← J.linear L]
  apply h
  rw [← he,← adjoin_centered]
  have e : (fun x => L (coords p x)) =
      ∑ i, L (Pi.single i 1) • centeredGen p i := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact row_expansion L _
  rw [e]
  apply Subalgebra.sum_mem
  intro i _
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

theorem row_card : finrank ℝ (Row ι) = Fintype.card ι := by
  rw [← (LinearMap.toContinuousLinearMap :
    ((ι → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Row ι).finrank_eq,finrank_linearMap]
  simp

end OrbitFactor.Tri
end Polygon
