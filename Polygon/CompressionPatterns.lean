import Polygon.CompressionIsolation

/-! # Counting merged runs

Use a dyadic decomposition of positive integer tuples. Either the full
product is small enough to enumerate every direction, or some coordinate
is large enough that erasing just that coordinate allows enumeration of
the remaining exponents and every chord multiplicity.
-/

noncomputable section
namespace Polygon
namespace Compression

open Unfolding Filter Finset

variable {n : ℕ} {P : Type*}

theorem tuples (h K : ℕ) :
    ∃ S : Finset (Fin h → ℕ), S.card ≤ (K+1)^h * 2^(K+h) ∧
      ∀ v : Fin h → ℕ, (∀ j, 1 ≤ v j) → (∏ j, v j) ≤ 2^K → v ∈ S := by
  let bins := univ.filter (fun b : Fin h → Fin (K+1) => ∏ j, 2^(b j).val ≤ (2:ℕ)^K)
  let cell := fun b : Fin h → Fin (K+1) =>
    Fintype.piFinset (fun j => range (2^(b j).val*2))
  refine ⟨bins.biUnion cell,?_,?_⟩
  · have hb : bins.card ≤ (K+1)^h := by
      apply (Finset.card_filter_le ..).trans
      simp
    have hc (b) (h' : b ∈ bins) : (cell b).card ≤ 2^(K+h) := by
      simp only [cell,Fintype.card_piFinset,card_range,prod_mul_distrib,prod_const,
        card_univ,Fintype.card_fin,pow_add (2:ℕ) K h]
      exact Nat.mul_le_mul_right _ (mem_filter.mp h').2
    exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ hc).trans
      (by simpa using Nat.mul_le_mul_right (2^(K+h)) hb))
  · intro v hpos hv
    have he (j) : Nat.log 2 (v j) ≤ K := by
      have h' := (single_le_prod' (f := v) (fun i _ => hpos i) (mem_univ j)).trans hv
      exact (Nat.log_mono_right h').trans_eq (Nat.log_pow (by decide : 1 < 2) _)
    let b := fun j => (⟨Nat.log 2 (v j),Nat.lt_succ_of_le (he j)⟩ : Fin (K+1))
    refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩,Fintype.mem_piFinset.mpr ?_⟩
    · exact (Finset.prod_le_prod' (fun i _ => Nat.pow_log_le_self 2
        (show v i ≠ 0 from (show 0 < v i from hpos i).ne'))).trans hv
    · intro j
      apply mem_range.mpr
      simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (v j)

private theorem vectors (n m : ℕ) :
    ∃ T : Finset (Fin n → ℕ), T.card ≤ 2^(4*n*m) ∧
      ∀ a : Fin n → ℕ, (∀ j, a j < 2^(4*m)) → a ∈ T := by
  refine ⟨Fintype.piFinset (fun _ => range (2^(4*m))),?_,
    fun a ha => Fintype.mem_piFinset.mpr fun j => mem_range.mpr (ha j)⟩
  simp only [Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
  rw [← pow_mul,show 4*m*n=4*n*m by ring]

private theorem split_runs {p m D : ℕ} (hD : (4*n+4)*(D+1) ≤ p) (v : Fin D → ℕ) (a : Fin n → ℕ)
    (hp : ∀ j, 1 ≤ v j) (hv : (∏ j, v j) ≤ 2^((p+4)*m))
    (ha : ∀ j, a j*(∏ k, v k) ≤ 2^((p+4)*m))
    (hl : 2^(p*m) < ∏ j, v j) :
    (∀ j, a j < 2^(4*m)) ∧ ∃ j, 1 < v j ∧
      (∀ i, 1 ≤ Function.update v j 1 i) ∧
      (∏ i, Function.update v j 1 i) ≤ 2^((p-4*n)*m) := by
  have hd : (4*n+4)*D ≤ p := by rw [mul_add,mul_one] at hD; omega
  have hn : 4*n ≤ p := by rw [mul_add,mul_one] at hD; omega
  constructor
  · intro j
    by_contra! hj
    apply (ha j).not_gt
    rw [add_mul,pow_add,mul_comm]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hl (by positivity))
      (Nat.mul_le_mul_right _ hj)
  have hx : ∃ j, 2^((4*n+4)*m) < v j := by
    by_contra! h
    apply hl.not_ge
    refine (Finset.prod_le_prod' (fun j _ => h j)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_right_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd)
  obtain ⟨j,hj⟩ := hx
  have h1 : 1 < v j := (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2)).trans_lt hj
  refine ⟨j,h1,fun i => ?_,?_⟩
  · by_cases hi : i = j
    · simp [hi]
    · simpa [hi] using hp i
  · have he : v j * (∏ i, Function.update v j 1 i) = ∏ i, v i := by
      rw [← mul_prod_erase _ (Function.update v j 1) (mem_univ j),
        Function.update_self,one_mul,← mul_prod_erase _ v (mem_univ j)]
      exact congrArg (v j * ·) (prod_congr rfl fun i hi =>
        Function.update_of_ne (mem_erase.mp hi).1 _ _)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^((4*n+4)*m))
    refine (Nat.mul_le_mul_right _ hj.le).trans (he.le.trans (hv.trans_eq ?_))
    rw [← pow_add,← add_mul,show 4*n+4+(p-4*n)=p+4 by omega]

/-- A pattern is a discrete shape and a tuple of positive integers, with
ones for unused slots. For each selected run the family is determined
by the shape, the scalar multiplicities and the *other* exponents. -/
def Patterns (U : Target n) (len : P → ℝ) (period : P → Prop)
    (copy : ℕ → P → Prop) : Prop :=
  ∀ B : ℕ, ∃ (D N C : ℕ) (dir : Fin N → (Fin D → ℕ) → ℝ)
    (family : Fin N → (Fin n → ℕ) → (Fin D → ℕ) → Fin D → Run n),
    ∀ p, ¬period p → ∃ w : Chain n, w.square.val = len p ^ 2 ∧
      (w.blocks.length ≤ B → ∃ (i : Fin N) (a : Fin n → ℕ) (v : Fin D → ℕ),
        (∀ j, 1 ≤ v j) ∧
        (∀ m : ℕ, (len p)^2 ≤ U.height * ((2:ℝ)^m)^2 →
          (∏ j, v j) ≤ C*2^m ∧ (∀ j, a j * (∏ k, v k) ≤ C*2^m)) ∧
        (direction w.blocks).val = dir i v ∧
        ∀ j, 1 < v j → let r := family i a (Function.update v j 1) j; ∃ t : ℚ, len p^2 = r.P U t ∧ ∀ k : ℕ, r.Aligned U k t → copy k p)

private theorem size_bound {N D m p : ℕ} (hm : 1 ≤ m) (hn : 4*n ≤ p)
    (hc : N*(D+1)*2^D*(p+1)^D*m^D ≤ 2^m) :
    N*(2^(4*n*m)*(((p-4*n)*m+1)^D * 2^((p-4*n)*m+D)*D)) +
      N*((p*m+1)^D*2^(p*m+D)) ≤ 2^((p+1)*m) := by
  have hq : (p-4*n)*m+1 ≤ (p+1)*m := by
    have := Nat.mul_le_mul_right m (Nat.sub_le p (4*n))
    rw [add_mul,one_mul]
    omega
  have hp : p*m+1 ≤ (p+1)*m := by rw [add_mul,one_mul];omega
  have he : 2^(4*n*m)*2^((p-4*n)*m+D) = (2:ℕ)^(p*m)*2^D := by
    rw [← pow_add,← pow_add,← add_assoc,← add_mul,show 4*n+(p-4*n)=p by omega]
  refine (Nat.add_le_add (Nat.mul_le_mul_left N (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right D (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq D)))))
    (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp D)))).trans ?_
  rw [show 2^(4*n*m)*(((p+1)*m)^D * 2^((p-4*n)*m+D)*D) =
      (2^(4*n*m)*2^((p-4*n)*m+D))*(((p+1)*m)^D*D) by ring,he,pow_add (2:ℕ) (p*m) D]
  calc
    _ = (N*(D+1)*2^D*(p+1)^D*m^D)*2^(p*m) := by rw [mul_pow]; ring
    _ ≤ 2^m*2^(p*m) := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← pow_add,add_mul,one_mul,add_comm]

theorem Patterns.sparse {U : Target n} {len : P → ℝ} {period : P → Prop}
    {copy : ℕ → P → Prop} (h : Patterns U len period copy) :
    Sparse U len period copy := by
  classical
  intro B
  obtain ⟨D,N,C,dir,family,h⟩ := h B
  let p := (4*n+4)*(D+1)
  have hn : 4*n ≤ p := by unfold p;rw [mul_add,mul_one];omega
  refine ⟨p+1,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop C,
    power_room D (N*(D+1)*2^D*(p+1)^D)] with m hm hcm hc
  obtain ⟨S,hs,hs'⟩ := tuples D (p*m)
  obtain ⟨T,ht,ht'⟩ := tuples D ((p-4*n)*m)
  obtain ⟨A,ha,ha'⟩ := vectors n m
  let I := (univ : Finset (Fin N))
  let J := (univ : Finset (Fin D))
  let R := (I ×ˢ (A ×ˢ (T ×ˢ J))).image
    fun z => family z.1 z.2.1 z.2.2.1 z.2.2.2
  let Q := (I ×ˢ S).image fun z => dir z.1 z.2
  refine ⟨⟨∅,R,Q⟩,?_,?_⟩
  · simp only [Catalog.size,card_empty,zero_add]
    refine le_trans (Nat.add_le_add (card_image_le (s := I ×ˢ (A ×ˢ (T ×ˢ J))))
      (card_image_le (s := I ×ˢ S))) ?_
    simp only [I,J,card_product,card_univ,Fintype.card_fin]
    exact (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ ht)))
      (Nat.mul_le_mul_left _ hs)).trans (size_bound hm hn hc)
  · intro z hz
    obtain ⟨w,hw,hw'⟩ := h z hz
    refine ⟨w,hw,fun hb hu => ?_⟩
    obtain ⟨i,a,v,hv,hb',hd,hj⟩ := hw' hb
    have hx : C*2^((p+1+1)*m) ≤ 2^((p+4)*m) := by
      refine (Nat.mul_le_mul_right _ (hcm.trans (Nat.lt_two_pow_self (n := m)).le)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    obtain ⟨hv',ha''⟩ := hb' _ hu
    by_cases hl : (∏ j, v j) ≤ 2^(p*m)
    · exact Or.inr (Or.inl (mem_image.mpr ⟨(i,v),mem_product.mpr
        ⟨mem_univ _,hs' _ hv hl⟩,hd.symm⟩))
    obtain ⟨ha₁,j,hj₁,hj₂,hj₃⟩ :=
      split_runs (p := p) (m := m) le_rfl v a hv (hv'.trans hx)
        (fun j => (ha'' j).trans hx) (lt_of_not_ge hl)
    exact Or.inr (Or.inr ⟨_,mem_image.mpr
      ⟨(i,a,Function.update v j 1,j),mem_product.mpr ⟨mem_univ _,
        mem_product.mpr ⟨ha' _ ha₁,mem_product.mpr ⟨ht' _ hj₂ hj₃,mem_univ _⟩⟩⟩,rfl⟩,
        hj j hj₁⟩)

/-- Select all labels successively and certify every competing cycle
with at most that many pieces. Only the raw pattern parametrization,
with no hypothesis on counts or isolation, is needed here. Selection can impose an
arbitrary lower bound on every twist, and all are multiples of 2n. -/
theorem admissible_of_patterns {ι : Type*} [Fintype ι] (hn : 5 ≤ n) (hne : n ≠ 6)
    (hr : 3 ≤ Fintype.card ι) (U : ι → Target n) (length : ι → ℕ → ℝ)
    (len : P → ℝ) (period : P → Prop) (copy : ι → ℕ → P → Prop)
    (hcover : ∀ i, Patterns (U i) len period (copy i)) (N : ι → ℕ)
    (hreal : ∀ i k, N i < k → 2*n ∣ k →
      Developed n (length i k) ∧ length i k ^ 2 = (U i).P k) :
    ∃ k : ι → ℕ, (∀ i, N i < k i ∧ 2*n ∣ k i) ∧
      (Pairwise fun i j => ¬ ∃ c : ground n,
        length i (k i) ^ 2 = length j (k j) ^ 2 * (c.val)^2) ∧
      ∀ {κ : Type} [Fintype κ] (p : κ → P) (geo : κ → κ → Bool → Prop),
        (∀ j, Developed n (len (p j))) →
        (∀ j, period (p j) → Fintype.card κ = 1) →
        (∀ j l sheet, geo j l sheet → Developed n (len (p j) + len (p l))) →
        (∑ i, length i (k i)) = (∑ j, len (p j)) → Fintype.card κ ≤ Fintype.card ι →
        Fintype.card κ = Fintype.card ι ∧ (∀ j, ¬period (p j)) ∧
        (∃! f : ι ≃ κ, ∀ i, len (p (f i)) = length i (k i) ∧ copy i (k i) (p (f i))) ∧
        (∀ j l, j ≠ l → ∀ sheet, ¬geo j l sheet) ∧
        (∀ σ : Equiv.Perm κ, (∀ j, len (p (σ j)) = len (p j)) → σ = 1) :=
  admissible hn hne hr U length len period copy (fun i => (hcover i).sparse) N hreal

end Compression
end Polygon
