import Polygon.OrbitFactorQuotient

/-! # A minimal sublist of homogeneous generators

Removing redundant coordinates preserves the degree bound. For a
minimal list, extracting the weight of a selected coordinate from a
putative linear relation modulo products would make that coordinate
redundant. This supplies the projection without a separate assumption.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Finset Module OrbitMetric Polynomial

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V → ℝ} {n : ℕ}

def skip (p : ι → V → ℝ) (i : ι) :=
  Algebra.adjoin ℝ (p '' {j | j ≠ i})

def weight (S : Subalgebra ℝ (V → ℝ)) (k : ℕ) : Submodule ℝ (V → ℝ) where
  carrier := {f | ∃ q : V → ℝ[X], (∀ x t, (q x).eval t = f (t • x)) ∧
    (fun x => (q x).coeff k) ∈ S}
  zero_mem' := ⟨0,by simp,by simp only [Pi.zero_apply,coeff_zero];exact S.zero_mem⟩
  add_mem' := by
    rintro f g ⟨F,hF,eF⟩ ⟨G,hG,eG⟩
    exact ⟨F+G,by simp [hF,hG],by simpa [Pi.add_def] using S.add_mem eF eG⟩
  smul_mem' := by
    rintro a f ⟨F,hF,eF⟩
    exact ⟨a • F,by simp [hF],by simpa [Pi.smul_def] using S.smul_mem eF a⟩

variable {S : Subalgebra ℝ (V → ℝ)} {k d : ℕ} {f : V → ℝ}

theorem weight_homogeneous (h : ∀ (t : ℝ) x, f (t • x) = t^d * f x) :
    f ∈ weight S k ↔ (d = k → f ∈ S) := by
  constructor
  · rintro ⟨q,hq,he⟩ rfl
    have e (x) : q x = C (f x) * X^d := by
      apply Polynomial.funext
      intro t
      rw [hq,h,eval_mul,eval_C,eval_pow,eval_X,mul_comm]
    simpa only [e,coeff_C_mul_X_pow,if_true] using he
  · intro ht
    refine ⟨fun x => C (f x) * X^d,fun x t => by rw [h,eval_mul,eval_C,eval_pow,eval_X,mul_comm],?_⟩
    by_cases hd : d = k
    · subst d;simpa only [coeff_C_mul_X_pow,if_true] using ht rfl
    · simp only [coeff_C_mul_X_pow,if_neg (Ne.symm hd)]
      exact S.zero_mem

theorem irredundant_degrees (hd : Degrees p n) (h : ∀ i, p i ∉ skip p i) :
    ∃ d : ι → ℕ, (∀ i, 0 < d i) ∧ (∀ i (t : ℝ) x, p i (t • x) = t^(d i) * p i x) := by
  choose d _ he using hd
  refine ⟨d,fun i => Nat.pos_of_ne_zero fun hi => h i ?_,he⟩
  have hc : p i = algebraMap ℝ (V → ℝ) (p i 0) := by
    ext x
    change p i x = p i 0
    simpa only [hi,pow_zero,one_mul,zero_smul] using (he i 0 x).symm
  rw [hc]
  exact (skip p i).algebraMap_mem _

variable {D : ι → ℕ}

theorem discarded_weight (hd : ∀ i, 0 < D i)
    (he : ∀ i (t : ℝ) x, p i (t • x) = t^(D i) * p i x) (i : ι) :
    discarded p ≤ weight (skip p i) (D i) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ (⟨c,rfl⟩|⟨m,hm,u,rfl⟩)
  · apply (weight_homogeneous (d:=0) (by simp)).mpr
    exact fun h => ((hd i).ne h).elim
  have hz (j : ι) (x : V) : coords p x j = p j x := by
    have hw := he j 0 0
    simp only [zero_smul,zero_pow (hd j).ne',zero_mul] at hw
    rw [coords,hw,sub_zero]
  simp only [hz]
  have hh (t : ℝ) (x : V) : (∏ j, p (u j) (t • x)) =
      t^(∑ j, D (u j)) * ∏ j, p (u j) x := by
    simp only [he,prod_mul_distrib,prod_pow_eq_pow_sum]
  apply (weight_homogeneous hh).mpr
  intro hsum
  have hneq (j : Fin m) : u j ≠ i := by
    intro hj
    have hcard : 0 < (univ.erase j).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    have hpos : 0 < ∑ k ∈ univ.erase j, D (u k) :=
      sum_pos (fun _ _ => hd _) (card_pos.mp hcard)
    rw [← add_sum_erase _ _ (mem_univ j),hj] at hsum
    omega
  have hp : (∏ j, p (u j)) ∈ skip p i :=
    (skip p i).prod_mem fun j _ => Algebra.subset_adjoin ⟨_,hneq j,rfl⟩
  convert hp using 1
  ext x
  rw [Finset.prod_apply]

variable [Fintype ι]

theorem independent_of_irredundant (hd : Degrees p n) (h : ∀ i, p i ∉ skip p i) :
    Independent p := by
  classical
  obtain ⟨D,hD,he⟩ := irredundant_degrees hd h
  have hz (j) : (fun x => coords p x j) = p j := by
    ext x
    have hj := he j 0 0
    simp only [zero_smul,zero_pow (hD j).ne',zero_mul] at hj
    rw [coords,hj,sub_zero]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  simp only [hz,← map_smul,← map_sum] at hc
  have hm : (∑ j, c j • p j) ∈ weight (skip p i) (D i) :=
    discarded_weight hD he i ((Submodule.Quotient.mk_eq_zero _).mp hc)
  rw [← add_sum_erase _ _ (mem_univ i)] at hm
  have hr : (∑ j ∈ univ.erase i, c j • p j) ∈ weight (skip p i) (D i) :=
    (weight _ _).sum_mem fun j hj => (weight _ _).smul_mem _
      ((weight_homogeneous (he j)).mpr fun _ =>
        Algebra.subset_adjoin ⟨j,(mem_erase.mp hj).1,rfl⟩)
  have hs := (weight (skip p i) (D i)).sub_mem hm hr
  rw [add_sub_cancel_right] at hs
  by_contra hne
  exact h i ((weight_homogeneous (he i)).mp
    (((weight (skip p i) (D i)).smul_mem_iff hne).mp hs) rfl)

/-- A sublist with the same polynomial algebra and independent classes. -/
theorem reduce (hd : Degrees p n) :
    ∃ s : Finset ι,
      let q := fun i : s => p i.val
      Independent q ∧ Algebra.adjoin ℝ (Set.range p) ≤ Algebra.adjoin ℝ (Set.range q) := by
  classical
  let S := Algebra.adjoin ℝ (Set.range p)
  let U := fun s : Finset ι => Algebra.adjoin ℝ (Set.range fun i : s => p i.val)
  let F := (univ : Finset ι).powerset.filter fun s => S ≤ U s
  have hu : S ≤ U univ := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin ⟨⟨i,mem_univ i⟩,rfl⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image F Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hu⟩⟩
  have hle := (mem_filter.mp hs).2
  let q := fun i : s => p i.val
  refine ⟨s,independent_of_irredundant (p:=q) (n:=n) (fun i => hd i.val) ?_,hle⟩
  intro i hi
  let t := s.erase i.val
  have hlt : t.card < s.card := card_erase_lt_of_mem i.property
  apply hlt.not_ge
  apply hmin t
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ t),hle.trans ?_⟩
  have mem (j : s) (hj : j ≠ i) : q j ∈ U t :=
    Algebra.subset_adjoin ⟨⟨j.val,mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩⟩,rfl⟩
  have hs' : skip q i ≤ U t := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    exact mem j hj
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  by_cases hj : j = i
  · subst j;exact hs' hi
  · exact mem j hj

theorem reduced_generators {G : Type} [Group G] {ρ : G →* (V →ₗ[ℝ] V)}
    (hg : Generates ρ p) (hi : ∀ i g x, p i (ρ g x) = p i x) (hd : Degrees p n) :
    ∃ s : Finset ι,
      let q := fun i : s => p i.val
      Generates ρ q ∧ (∀ i g x, q i (ρ g x) = q i x) ∧
        Degrees q n ∧ Nonempty (Projection q) := by
  obtain ⟨s,hs,hA⟩ := reduce hd
  refine ⟨s,⟨fun i => hg.1 i.val,fun f hf ha => hA (hg.2 f hf ha)⟩,
    fun i => hi i.val,fun i => hd i.val,hs.projection⟩

end OrbitFactor
end Polygon
