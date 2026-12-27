import Polygon.OrbitDegreeCount

/-! # The degree bound for any minimal homogeneous system

If a listed generator has degree d, all terms of degree below d can
be formed without using it. The degree-n system constructed on the
slice therefore rules out a generator of degree greater than n in any
irredundant homogeneous system.
-/

noncomputable section
namespace Polygon
namespace Dihedral
open Module Finset OrbitFactor OrbitMetric Polynomial

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V → ℝ} {q : κ → V → ℝ}

/-- All scaling coefficients below d belong to S. -/
def below (S : Subalgebra ℝ (V → ℝ)) (d : ℕ) : Subalgebra ℝ (V → ℝ) where
  carrier := {f | ∃ F : V → ℝ[X], (∀ x t, (F x).eval t = f (t • x)) ∧
    ∀ k < d, (fun x => (F x).coeff k) ∈ S}
  algebraMap_mem' c := by
    refine ⟨fun _ => C c,by simp,fun k _ => ?_⟩
    exact S.algebraMap_mem ((C c).coeff k)
  add_mem' := by
    rintro f g ⟨F,hF,eF⟩ ⟨G,hG,eG⟩
    exact ⟨F+G,by simp [hF,hG],fun k h => by
      simpa [Pi.add_def] using S.add_mem (eF k h) (eG k h)⟩
  mul_mem' := by
    rintro f g ⟨F,hF,eF⟩ ⟨G,hG,eG⟩
    refine ⟨F*G,by simp [hF,hG],fun k h => ?_⟩
    simp only [Pi.mul_apply,coeff_mul]
    rw [← Finset.sum_fn]
    refine S.sum_mem fun ab hab => ?_
    have he : ab.1+ab.2 = k := by simpa using hab
    exact S.mul_mem (eF _ (show ab.1 < d by omega)) (eG _ (show ab.2 < d by omega))

variable {D : ι → ℕ}
theorem below_skip (he : ∀ j (t : ℝ) x, p j (t • x) = t^(D j) * p j x) (i : ι) :
    Algebra.adjoin ℝ (Set.range p) ≤ below (skip p i) (D i) := by
  classical
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  refine ⟨fun x => C (p j x) * X^(D j),fun x t => by
    rw [he,eval_mul,eval_C,eval_pow,eval_X,mul_comm],fun k hk => ?_⟩
  by_cases h : k = D j
  · subst k
    simp only [coeff_C_mul_X_pow,if_true]
    exact Algebra.subset_adjoin ⟨j,fun hj => (ne_of_lt hk) (congrArg D hj),rfl⟩
  · simp only [coeff_C_mul_X_pow,if_neg h]
    exact (skip p i).zero_mem

theorem bound_of_irredundant {G : Type} [Group G] {ρ : G →* (V →ₗ[ℝ] V)}
    {n : ℕ} (hq : Generates ρ q) (hq' : ∀ j g x, q j (ρ g x) = q j x)
    (hd : Degrees q n)
    (hp : Generates ρ p) (hp' : ∀ i g x, p i (ρ g x) = p i x)
    (he : ∀ i (t : ℝ) x, p i (t • x) = t^(D i) * p i x)
    (hm : ∀ i, p i ∉ skip p i) (i : ι) : D i ≤ n := by
  by_contra! hi
  have hs : Algebra.adjoin ℝ (Set.range q) ≤ skip p i := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    obtain ⟨k,hk,hk'⟩ := hd j
    obtain ⟨F,hF,eF⟩ := below_skip he i (hp.2 _ (hq.1 j) (hq' j))
    exact (weight_homogeneous hk').mp ⟨F,hF,eF k (hk.trans_lt hi)⟩ rfl
  exact hm i (hs (hq.2 _ (hp.1 i) (hp' i)))

variable [Fintype ι]

omit [InnerProductSpace ℝ V] in
theorem irredundant (J : Projection p) (i : ι) : p i ∉ skip p i := by
  classical
  let e : ι → ℝ := Pi.single i 1
  let H := fun f : V → ℝ => ∀ (m : ℕ) (u : Fin m → ι), (∀ j, u j ≠ i) →
    J.project (fun x => f x * ∏ j, coords p x (u j)) e = 0
  have one : H 1 := by
    intro m u hu
    simp only [Pi.one_apply,one_mul]
    match m with
    | 0 => simp only [Fin.prod_univ_zero,J.constant,_root_.zero_apply]
    | 1 =>
      simp only [Fin.prod_univ_one]
      change J.project (fun x => (ContinuousLinearMap.proj (u 0) : Row ι) (coords p x)) e = 0
      rw [J.linear]
      exact Pi.single_eq_of_ne (hu 0) _
    | m+2 => rw [J.products (m+2) (by omega),_root_.zero_apply]
  have hplus {f g} (hf : H f) (hg : H g) : H (f+g) := by
    intro m u hu
    simp only [Pi.add_apply,add_mul]
    rw [← Pi.add_def,map_add,_root_.add_apply,hf m u hu,hg m u hu,add_zero]
  have hscale {f} (hf : H f) (c : ℝ) : H (c • f) := by
    intro m u hu
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    change J.project (c • (fun x => f x * ∏ j, coords p x (u j))) e = 0
    rw [map_smul,_root_.smul_apply,hf m u hu,smul_zero]
  have stable {f} (hf : f ∈ Algebra.adjoin ℝ (p '' {j | j ≠ i})) :
      ∀ g, H g → H (f*g) := by
    induction hf using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨j,hj,rfl⟩ := h
      intro g hg
      have hk : H ((fun x => coords p x j) * g) := by
        intro m u hu
        let v : Fin (m+1) → ι := Fin.cons j u
        have hv : ∀ k, v k ≠ i := by
          intro k
          cases k using Fin.cases with
          | zero => simpa [v] using (show j ≠ i from hj)
          | succ l => simpa [v] using hu l
        simpa only [v,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.mul_apply,
          mul_assoc,mul_left_comm] using hg (m+1) v hv
      have hEq : p j*g = (fun x => coords p x j)*g + (p j 0) • g := by
        ext x
        simp [coords,sub_mul]
      rw [hEq]
      exact hplus hk (hscale hg _)
    | algebraMap c => exact fun g hg => hscale hg c
    | add _ _ _ _ h k =>
      intro g hg
      rw [add_mul]
      exact hplus (h g hg) (k g hg)
    | mul _ _ _ _ h k =>
      intro g hg
      rw [mul_assoc]
      exact h _ (k g hg)
  intro hi
  have hp : H (p i) := by simpa only [mul_one] using stable hi 1 one
  have hz : J.project (p i) e = 0 := by simpa using hp 0 Fin.elim0 (fun k => k.elim0)
  have he : (fun x => (ContinuousLinearMap.proj i : Row ι) (coords p x)) =
      p i - (fun _ => p i 0) := rfl
  have ht := J.linear (ContinuousLinearMap.proj i)
  rw [he,map_sub,J.constant,sub_zero] at ht
  rw [ht] at hz
  simp [e] at hz


open OrbitMark in
theorem noether {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {p : ι → space n → ℝ} {d : ι → ℕ}
    (hp : Generates (V:=↥(space n)) (G:=DihedralGroup n) (action n) p)
    (hi : ∀ i g x, p i (action n g x) = p i x)
    (he : ∀ i (t : ℝ) x, p i (t • x) = t^(d i) * p i x)
    (hc : Independent p) :
    (∀ i, 0 < d i ∧ d i ≤ n) ∧ Fintype.card ι ≤ (3*n-3).choose n - 1 := by
  obtain ⟨J⟩ := hc.projection
  have h := irredundant J
  let A := invariants hn
  have hd := bound_of_irredundant A.generates A.invariant A.degrees hp hi he h
  refine ⟨fun i => ⟨Nat.pos_of_ne_zero fun hz => h i ?_,hd i⟩,
    count hn (⟨p,hp,hi,fun i => ⟨d i,hd i,he i⟩,J⟩ : Invariants n ι)⟩
  have hh : p i = algebraMap ℝ (↥(space n) → ℝ) (p i 0) := by
    ext x
    change p i x = p i 0
    simpa only [hz,pow_zero,one_mul,zero_smul] using (he i 0 x).symm
  rw [hh]
  exact (skip p i).algebraMap_mem _

end Dihedral
end Polygon
