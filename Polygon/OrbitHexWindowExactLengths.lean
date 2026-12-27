import Polygon.OrbitHexWavePrimitive

/-! # Rigidity of the selected hexagonal length sums without a bound on the number of legs

A positive lattice length in the rational square class of a selected arm
cannot be shorter than that arm. Matching the three radical classes
therefore accounts for the entire length. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Physical Transfer OrbitMark Finset

/-- The product of the two lengths is a rational square root of an
integer and hence an integer. Its square is divisible by the squarefree
radicand, so the product itself is divisible by that radicand. -/
lemma selected_minimal {a b : ℝ} {m n : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hm : Selected m)
    (h₁ : a^2 = (m : ℝ)) (h₂ : b^2 = (n : ℝ)) (hq : b/a ∈ Radical.base) :
    a ≤ b := by
  have h : b*a ∈ Radical.base := by
    have he := Radical.base.mul_mem hq (Radical.base.intCast_mem m)
    rwa [← h₁, sq, ← mul_assoc, div_mul_cancel₀ _ ha.ne'] at he
  have he : (b*a)^2 = ((n*m : ℤ) : ℝ) := by rw [mul_pow,h₁,h₂,Int.cast_mul]
  have hpos : 0 < n*m := by
    have hh : (0:ℝ) < ((n*m : ℤ) : ℝ) := he ▸ by positivity
    exact_mod_cast hh
  have hsq : IsSquare (n*m) := by
    by_contra hh
    have hrat := irrational_sqrt_intCast_iff.mpr ⟨hh,hpos.le⟩
    rw [← he,Real.sqrt_sq (by positivity)] at hrat
    exact hrat h
  obtain ⟨q,hq'⟩ := hsq
  have hd : m ∣ q := by
    apply (hm.squarefree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [sq,← hq']
    exact dvd_mul_left _ _
  have hne : q ≠ 0 := by intro hq₀; rw [hq',hq₀,mul_zero] at hpos; exact lt_irrefl _ hpos
  have hle : m ≤ |q| := Int.le_of_dvd (abs_pos.mpr hne) (by
    rcases le_total 0 q with hq₀|hq₀
    · rwa [abs_of_nonneg hq₀]
    rw [abs_of_nonpos hq₀]
    exact dvd_neg.mpr hd)
  have he' : b*a = |(q : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq (show 0 ≤ b*a by positivity),he,hq',
      Int.cast_mul,sq]
  apply le_of_mul_le_mul_right _ ha
  rw [←sq,h₁,he']
  exact_mod_cast hle

lemma segment_selected (j : Fin 12) (i : Fin 3) :
    ∃ m : ℤ, Selected m ∧ segment j i ^ 2 = (m : ℝ) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · refine ⟨↑(radicand 17),⟨radicand 17,prime_samples 0,large_samples 0,.inl rfl⟩,?_⟩
    change √(radicand 17)^2 = _
    rw [sq_sqrt (by positivity),Int.cast_natCast]
  · refine ⟨↑(radicand 24),⟨radicand 24,prime_samples 1,large_samples 1,.inl rfl⟩,?_⟩
    change √(radicand 24)^2 = _
    rw [sq_sqrt (by positivity),Int.cast_natCast]
  · have hp := prime_samples (Concrete.index j)
    have hg := large_samples (Concrete.index j)
    rw [Concrete.index,trial_parameters] at hp hg
    refine ⟨3*↑(radicand (trials j)),⟨_,hp,hg,.inr rfl⟩,?_⟩
    change (√3*√(radicand (trials j)))^2 = _
    rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity)]
    push_cast
    rfl

/-- Any finite family of positive lengths whose squares are integers
and whose sum is the selected length consists of exactly the three
prescribed lengths, with no repetition and no geometric merger. -/
theorem integer_forced {ι : Type} [Fintype ι] (j : Fin 12) (t : ι → ℝ)
    (hr : ∀ i, 0 < t i ∧ ∃ n : ℤ, (t i)^2 = (n:ℝ))
    (hs : ∑ i, t i = baseLength (trials j)) :
    Fintype.card ι = 3 ∧ (∃! e : Fin 3 ≃ ι, ∀ i, t (e i) = segment j i) ∧
      Function.Injective t ∧ Pairwise fun i k => (t i + t k)^2 ∉ Radical.base := by
  classical
  have ht (i) : 0 < t i ∧ (t i)^2 ∈ Radical.base := by
    obtain ⟨hp,n,he⟩ := hr i
    exact ⟨hp,he.symm ▸ Radical.base.intCast_mem n⟩
  let a := fun i => (⟨segment j i,segment_root j i⟩ : Radicals.Root Radical.base)
  let b := fun i => (⟨t i,ht i⟩ : Radicals.Root Radical.base)
  have ha : Pairwise fun i k => (a i).val / (a k).val ∉ Radical.base :=
    fun i k h hv => segment_classes j h ((Radicals.same_square_class (a i) (a k)).mp hv)
  have hsum := (segment_sum j).trans hs.symm
  obtain ⟨f,hf,he⟩ := Radicals.matching_injection (b:=b) ha hsum
  have hmin (i) : segment j i ≤ t (f i) := by
    obtain ⟨m,hm,h₁⟩ := segment_selected j i
    obtain ⟨h₂,n,hn⟩ := hr (f i)
    exact selected_minimal (segment_root j i).1 h₂ hm h₁ hn
      ((Radicals.character_eq_iff (b (f i)) (a i)).mp (he i))
  have hle : (∑ i, t i) ≤ ∑ i ∈ univ.image f, t i := by
    rw [sum_image hf.injOn,← hsum]
    exact sum_le_sum fun i _ => hmin i
  have hg : Function.Surjective f := by
    intro u
    by_contra hn
    have hu : u ∉ univ.image f := fun h => hn (by simpa using h)
    have h₀ := sum_le_sum_of_subset_of_nonneg (f:=t)
      (subset_univ (insert u (univ.image f))) (fun i _ _ => (ht i).1.le)
    rw [sum_insert hu] at h₀
    linarith [(ht u).1]
  exact forced j t ht hs (by simpa using Fintype.card_le_of_surjective f hg)

theorem legs_forced_unrestricted {ι : Type} [Fintype ι] (j : Fin 12) (t : ι → Leg 6)
    (hs : ∑ i, (t i).length 0 = baseLength (trials j)) :
    Fintype.card ι = 3 ∧ (∃! e : Fin 3 ≃ ι, ∀ i, (t (e i)).length 0 = segment j i) ∧
      Function.Injective (fun i => (t i).length 0) ∧ Pairwise fun i k =>
        ((t i).length 0 + (t k).length 0)^2 ∉ Radical.base := by
  apply integer_forced j _ _ hs
  intro i
  obtain ⟨x,y,hxy⟩ := outgoing_mem (t i)
  exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (t i).nonzero),_,norm_integer hxy⟩

end Polygon.Hexagon.Packet
