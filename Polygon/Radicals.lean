import Mathlib

/-! # Distinct square classes in arm sums

This is the arithmetic step of the admissible-cycle lemma. Work over an
arbitrary real subfield K, so the same argument applies to the real
cyclotomic field and to the rational case. Each radical gives a sign
character on the Galois group of the algebraic closure of K inside ℂ.
Dedekind independence extracts the total length in a single class.
-/

noncomputable section
namespace Polygon
namespace Radicals

open Finset IntermediateField

section Characters
variable {G L ι κ : Type*} [Group G] [Field L] [Fintype ι] [Fintype κ]

/-- Dedekind independence supplies one linear functional for reading
the coefficient of a given character, also when some terms repeat. -/
theorem coefficient [DecidableEq (G →* L)] (x : G →* L)
    (a : ι → G →* L) (b : κ → G →* L) (u : ι → L) (v : κ → L)
    (h : ∑ i, u i • (a i : G → L) = ∑ j, v j • (b j : G → L)) :
    (∑ i, if a i = x then u i else 0) = ∑ j, if b j = x then v j else 0 := by
  let e := fun f : G →* L => (f : G → L)
  let V := Submodule.span L (Set.range e)
  let t := fun f : G →* L => (⟨e f,Submodule.subset_span (Set.mem_range_self f)⟩ : V)
  have hi : LinearIndependent L e := linearIndependent_monoidHom G L
  let p := (Finsupp.lapply x).comp hi.repr
  have hp (f : G →* L) : p (t f) = if f = x then 1 else 0 := by
    unfold p
    rw [LinearMap.comp_apply,hi.repr_eq_single f _ rfl,Finsupp.lapply_apply,
      Finsupp.single_apply]
  have ht : ∑ i, u i • t (a i) = ∑ j, v j • t (b j) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using h
  have h' := congrArg p ht
  simpa only [map_sum,map_smul,hp,smul_eq_mul,mul_ite,mul_one,mul_zero] using h'

end Characters

variable {K : Subfield ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Each piece has positive real length and square in K. -/
abbrev Root (K : Subfield ℝ) := {x : ℝ // 0 < x ∧ x ^ 2 ∈ K}

abbrev Closure (K : Subfield ℝ) := ↥(algebraicClosure K ℂ)

abbrev Aut (K : Subfield ℝ) := Closure K ≃ₐ[K] Closure K

def embed (x : Root K) : Closure K := by
  refine ⟨(x.val:ℂ),mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by norm_num : 0 < 2) ?_)⟩
  rw [← Complex.ofReal_pow]
  exact isAlgebraic_algebraMap (A := ℂ) (⟨x.val^2,x.property.2⟩ : K)

theorem embed_ne (x : Root K) : embed x ≠ 0 := by
  intro he
  exact x.property.1.ne' (Complex.ofReal_injective
    (show (x.val:ℂ) = (↑(0:ℝ):ℂ) from congrArg Subtype.val he))

theorem embed_sq (x : Root K) :
    (embed x)^2 = algebraMap K (Closure K) ⟨x.val^2,x.property.2⟩ := by
  apply Subtype.ext
  exact (Complex.ofReal_pow _ _).symm

def character (x : Root K) : Aut K →* Closure K where
  toFun σ := σ (embed x) / embed x
  map_one' := div_self (embed_ne x)
  map_mul' σ τ := by
    have he : τ (embed x) = embed x ∨ τ (embed x) = -embed x := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow,embed_sq,τ.commutes]
    change σ (τ (embed x)) / embed x = σ (embed x) / embed x * (τ (embed x) / embed x)
    rcases he with h|h
    · rw [h,div_self (embed_ne x),mul_one]
    · rw [h,map_neg,neg_div,neg_div,div_self (embed_ne x),mul_neg_one]

theorem embed_mul (x : Root K) (σ : Aut K) :
    embed x * character x σ = σ (embed x) := mul_div_cancel₀ _ (embed_ne x)

theorem embed_injective : Function.Injective (embed (K := K)) := by
  intro x y h
  exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))

theorem character_eq_iff (x y : Root K) :
    character x = character y ↔ x.val / y.val ∈ K := by
  have hr : embed x / embed y ∈ (⊥ : IntermediateField K (Closure K)) ↔ x.val/y.val ∈ K := by
    rw [IntermediateField.mem_bot]
    constructor
    · rintro ⟨q,hq⟩
      have hh : (q.val:ℂ) = (x.val:ℂ)/y.val := congrArg Subtype.val hq
      rw [← Complex.ofReal_div] at hh
      exact (Complex.ofReal_injective hh) ▸ q.property
    · intro h
      exact ⟨⟨x.val/y.val,h⟩,Subtype.ext (Complex.ofReal_div _ _)⟩
  rw [← hr,InfiniteGalois.mem_bot_iff_fixed]
  have hx := embed_ne x
  have hy := embed_ne y
  constructor
  · intro h σ
    rw [map_div₀,← embed_mul,← embed_mul y,h]
    have hne : character y σ ≠ 0 := div_ne_zero ((map_ne_zero σ).mpr hy) hy
    exact mul_div_mul_right _ _ hne
  · intro h
    apply MonoidHom.ext
    intro σ
    have hh := h σ
    rw [map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr hy) hy] at hh
    exact (div_eq_div_iff hx hy).mpr (hh.trans (mul_comm _ _))

/-- The quotient criterion agrees with equality of the square classes
of the squares of the positive lengths. -/
theorem same_square_class (x y : Root K) :
    x.val/y.val ∈ K ↔ ∃ c : K, x.val^2 = y.val^2*(c.val)^2 := by
  have hy := y.property.1.ne'
  constructor
  · intro h
    refine ⟨⟨x.val/y.val,h⟩,?_⟩
    change x.val^2 = y.val^2*(x.val/y.val)^2
    field_simp
  · rintro ⟨c,hc⟩
    rw [← mul_pow] at hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h|h
    · rw [h,mul_div_cancel_left₀ _ hy]
      exact c.property
    · rw [h,neg_div,mul_div_cancel_left₀ _ hy]
      exact K.neg_mem c.property

/-- Equality of the real sums gives equality of the coefficients in
each character, even without a bound on the number of pieces. -/
theorem class_total [DecidableEq (Aut K →* Closure K)] (x : Root K)
    (a : ι → Root K) (b : κ → Root K)
    (h : ∑ i, (a i).val = ∑ j, (b j).val) :
    (∑ i, if character (a i) = character x then embed (a i) else 0) =
     ∑ j, if character (b j) = character x then embed (b j) else 0 := by
  have hs : ∑ i, embed (a i) = ∑ j, embed (b j) := by
    apply Subtype.ext
    rw [IntermediateField.coe_sum,IntermediateField.coe_sum]
    exact (Complex.ofReal_sum _ _).symm.trans
      ((congrArg Complex.ofReal h).trans (Complex.ofReal_sum _ _))
  refine coefficient (character x) (fun i => character (a i)) (fun j => character (b j))
    (fun i => embed (a i)) (fun j => embed (b j)) ?_
  funext σ
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,embed_mul,← map_sum,hs]

open scoped Classical

omit [Fintype ι] in
/-- Different square classes give distinct characters. -/
theorem character_injective {a : ι → Root K}
    (h : Pairwise fun i j => (a i).val / (a j).val ∉ K) :
    Function.Injective (fun i => character (a i)) := by
  intro i j he
  by_contra hn
  exact h hn ((character_eq_iff _ _).mp he)

set_option maxHeartbeats 600000 in
/-- Independence over the original real subfield, with no assumptions
about multiplicative independence of the underlying classes. -/
theorem independent {a : ι → Root K}
    (h : Pairwise fun i j => (a i).val / (a j).val ∉ K) :
    LinearIndependent K (fun i => (a i).val) := by
  let u := algebraMap K (Closure K)
  have hi : LinearIndependent (Closure K) (fun j => (character (a j) : Aut K → Closure K)) :=
    (linearIndependent_monoidHom (Aut K) (Closure K)).comp _
    (character_injective h)
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro f hf i
  have hs : ∑ j, u (f j) * embed (a j) = 0 := by
    apply Subtype.ext
    rw [IntermediateField.coe_sum]
    have h' := congrArg Complex.ofReal hf
    simp only [Complex.ofReal_sum,Complex.ofReal_zero,Subfield.smul_def,smul_eq_mul,
      Complex.ofReal_mul] at h'
    exact h'
  have hv := hi (fun j => u (f j) * embed (a j)) (by
    funext σ
    change (∑ j, (u (f j) * embed (a j)) • (character (a j) : Aut K → Closure K)) σ = 0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,embed_mul]
    simpa only [u,map_sum,map_zero,map_mul,σ.commutes] using congrArg σ hs) i
  exact (map_eq_zero_iff u u.injective).mp ((mul_eq_zero.mp hv).resolve_right (embed_ne _))

/-- With one term on the left in each class, the length of that term
equals the total contributed by pieces in exactly the same class. -/
theorem total_per_arm {a : ι → Root K} {b : κ → Root K}
    (h : Pairwise fun i j => (a i).val / (a j).val ∉ K)
    (hs : ∑ i, (a i).val = ∑ j, (b j).val) (i : ι) :
    embed (a i) = ∑ j, if character (b j) = character (a i) then embed (b j) else 0 := by
  classical
  have hh := class_total (a i) a b hs
  simpa only [(character_injective h).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hh

/-- Every selected label is hit by a piece. No upper bound on the
number of pieces is used here. -/
theorem matching_injection {a : ι → Root K} {b : κ → Root K}
    (h : Pairwise fun i j => (a i).val / (a j).val ∉ K)
    (hs : ∑ i, (a i).val = ∑ j, (b j).val) :
    ∃ f : ι → κ, Function.Injective f ∧ ∀ i, character (b (f i)) = character (a i) := by
  have hex (i : ι) : ∃ j, character (b j) = character (a i) := by
    by_contra! hn
    have hh := total_per_arm h hs i
    simp only [if_neg (hn _),Finset.sum_const_zero] at hh
    exact embed_ne _ hh
  choose f hf using hex
  refine ⟨f,?_,hf⟩
  intro i j he
  exact character_injective h ((hf i).symm.trans
    ((congrArg (fun u => character (b u)) he).trans (hf j)))

/-- The bound on the number of pieces rules out all splitting. The
bijection is unique even when different physical routes are allowed. -/
theorem no_splitting {a : ι → Root K} {b : κ → Root K}
    (h : Pairwise fun i j => (a i).val / (a j).val ∉ K)
    (hs : ∑ i, (a i).val = ∑ j, (b j).val)
    (hc : Fintype.card κ ≤ Fintype.card ι) :
    ∃! f : ι ≃ κ, ∀ i, b (f i) = a i := by
  obtain ⟨f,hf,he⟩ := matching_injection h hs
  have hcard := le_antisymm (Fintype.card_le_of_injective f hf) hc
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩)
  have htag (i : ι) : character (b (e i)) = character (a i) := he i
  have hb : Function.Injective (fun j => character (b j)) := by
    intro j k hjk
    obtain ⟨i,rfl⟩ := e.surjective j
    obtain ⟨l,rfl⟩ := e.surjective k
    exact congrArg e (character_injective h ((htag i).symm.trans (hjk.trans (htag l))))
  refine ⟨e,?_,?_⟩
  · intro i
    have hh := total_per_arm h hs i
    rw [← htag i] at hh
    apply embed_injective
    symm
    simpa only [hb.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hh
  · intro f' hf'
    apply Equiv.ext
    intro i
    exact hb ((congrArg character (hf' i)).trans (htag i).symm)

/-- A sum of two terms of different square classes cannot be a
single straight-chain length. -/
theorem no_merge {x y : ℝ} (hx : x^2 ∈ K) (hy : y^2 ∈ K) (hy' : y ≠ 0)
    (h : x/y ∉ K) : (x+y)^2 ∉ K := by
  intro hs
  apply h
  rw [show x/y = ((x+y)^2-x^2-y^2)/((1+1)*y^2) by field_simp; ring]
  exact K.div_mem (K.sub_mem (K.sub_mem hs hx) hy) (K.mul_mem (K.add_mem K.one_mem K.one_mem) hy)

/-- Isolation in the notation of the paper. Each family of at most as
many pieces as arms, having the same total, has the same individual
lengths by a unique matching of the labels. -/
theorem label_forcing (K : Subfield ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i ^ 2 ∈ K) (hb : ∀ j, 0 < b j ∧ b j ^ 2 ∈ K)
    (hd : Pairwise fun i j => ¬ ∃ c : K, a i ^ 2 = a j ^ 2 * (c.val)^2)
    (hs : ∑ i, a i = ∑ j, b j) (hc : Fintype.card κ ≤ Fintype.card ι) :
    Fintype.card κ = Fintype.card ι ∧ (∃! f : ι ≃ κ, ∀ i, b (f i) = a i) ∧
      Function.Injective b ∧ Pairwise fun j k => (b j+b k)^2 ∉ K := by
  let x := fun i => (⟨a i,ha i⟩ : Root K)
  let y := fun j => (⟨b j,hb j⟩ : Root K)
  have hx : Pairwise fun i j => (x i).val / (x j).val ∉ K := by
    intro i j h h'
    exact hd h ((same_square_class _ _).mp h')
  obtain ⟨f,hf,hu⟩ := no_splitting (b := y) hx hs hc
  have he (i) : b (f i) = a i := congrArg Subtype.val (hf i)
  have hp : Pairwise fun j k => (b j+b k)^2 ∉ K := by
    intro j k h
    obtain ⟨i,rfl⟩ := f.surjective j
    obtain ⟨l,rfl⟩ := f.surjective k
    rw [he,he]
    exact no_merge (ha i).2 (ha l).2 (ha l).1.ne' (hx (fun h' => h (congrArg f h')))
  refine ⟨(Fintype.card_congr f).symm,⟨f,he,?_⟩,?_,hp⟩
  · intro f' hf'
    exact hu f' (fun i => Subtype.ext (hf' i))
  · intro j k h
    by_contra hn
    apply hp hn
    rw [h,show b k + b k = (1+1)*b k by ring,mul_pow]
    exact K.mul_mem (K.pow_mem (K.add_mem K.one_mem K.one_mem) 2) (hb k).2

end Radicals
end Polygon
