import Polygon.CompressionAlignment
import Polygon.CompressionPell

/-! # A uniform bound for the square classes met by the final twist

The bound is uniform even in the chosen class. After one common
denominator is cleared, the conjugate Pell variable v is integral
because v² = u² - c. This does not require a denominator bound on
the square root representing an individual solution.
-/

noncomputable section
namespace Polygon
namespace Compression
open Unfolding Real NumberField Polynomial IntermediateField Finset

variable {n : ℕ}

theorem finite_ground (n : ℕ) : NumberField (ground n) := by
  let x := 2*cos (π/n)
  have hx : IsIntegral ℤ x := by
    simpa [x,div_eq_mul_inv,mul_comm] using Real.isIntegral_two_mul_cos_rat_mul_pi (1/(n:ℚ))
  let E := IntermediateField.adjoin ℚ {x}
  haveI : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (hx.tower_top (A := ℚ))
  have he : ground n ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    exact fun z hz => (IntermediateField.subset_adjoin ℚ {x}) hz
  let g := ((ground n).subtype.codRestrict E fun z => he z.property).toRatAlgHom
  haveI : FiniteDimensional ℚ (ground n) :=
    Module.Finite.of_injective g.toLinearMap g.injective
  exact NumberField.mk

attribute [local instance] finite_ground

set_option synthInstance.maxHeartbeats 100000 in
theorem quadratic_field {K : Subfield ℝ} [NumberField K] (r : ℝ) (hr : r^2 ∈ K) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : K →+* E) (s : E),
      Module.finrank ℚ E ≤ Module.finrank ℚ K * 2 ∧ s^2 = f ⟨r^2,hr⟩ := by
  let P : Polynomial K := X^2 - C ⟨r^2,hr⟩
  have hp : P.Monic := monic_X_pow_sub_C _ (by norm_num)
  have he : aeval r P = 0 := by
    rw [show P = X^2 - C (⟨r^2,hr⟩ : K) by rfl,map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hi : IsIntegral K r := ⟨P,hp,he⟩
  let E := IntermediateField.adjoin K {r}
  haveI : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hi
  haveI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  haveI : Module.Free K E := by unfold E; infer_instance
  refine ⟨E,inferInstance,NumberField.mk,algebraMap K E,⟨r,mem_adjoin_simple_self K r⟩,?_,?_⟩
  · rw [← Module.finrank_mul_finrank ℚ K E]
    apply Nat.mul_le_mul_left
    rw [show Module.finrank K E = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_natDegree (minpoly.min K r hp he)).trans_eq natDegree_X_pow_sub_C
  · apply Subtype.ext
    rfl

theorem quadratic_extension {K : Subfield ℝ} [NumberField K] (a : K) (ha : 0 ≤ a.val) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : K →+* E) (s : E),
      Module.finrank ℚ E ≤ Module.finrank ℚ K * 2 ∧ s^2 = f a := by
  have hr : (√a.val)^2 ∈ K := by rw [Real.sq_sqrt ha]; exact a.property
  obtain ⟨E,hE,hF,f,s,hd,hs⟩ := quadratic_field (√a.val) hr
  exact ⟨E,hE,hF,f,s,hd,hs.trans (congrArg f (Subtype.ext (Real.sq_sqrt ha)))⟩

theorem denominators {K : Type} [Field K] [NumberField K] (A D C : K) :
    ∃ t : K, t ≠ 0 ∧ IsIntegral ℤ (t*A) ∧ IsIntegral ℤ (t*D) ∧ IsIntegral ℤ (t*C) := by
  classical
  haveI : Algebra.IsAlgebraic ℤ K := ⟨fun x =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)⟩
  obtain ⟨t,ht,hs⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ({A,D,C} : Finset K)
  refine ⟨(t:K),by exact_mod_cast ht,?_,?_,?_⟩
  · simpa [zsmul_eq_mul] using hs A (by simp)
  · simpa [zsmul_eq_mul] using hs D (by simp)
  · simpa [zsmul_eq_mul] using hs C (by simp)

theorem height {K : Type} [Field K] [NumberField K] (A D c : K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ σ : K →+* ℂ, ‖σ c‖ ≤ M ∧ ‖σ A‖+‖σ D‖ ≤ M := by
  classical
  let g := fun σ : K →+* ℂ => ‖σ c‖+‖σ A‖+‖σ D‖
  have h (σ) : 0 ≤ g σ := by unfold g; positivity
  refine ⟨1 + ∑ σ, g σ, le_add_of_nonneg_right (sum_nonneg fun i _ => h i),?_⟩
  intro σ
  have hσ := Finset.single_le_sum (f := g) (fun i _ => h i) (mem_univ σ)
  have he : ‖σ c‖+‖σ A‖+‖σ D‖ ≤ ∑ τ, g τ := hσ
  constructor <;> linarith [norm_nonneg (σ c),norm_nonneg (σ A),norm_nonneg (σ D)]

theorem pell_of_square {K : Subfield ℝ} [NumberField K] (A D C t : K)
    (hA : A ≠ 0) (ht : t ≠ 0) (hc : (t*D)^2 - 4*(t*A)*(t*C) ≠ 0)
    (h₁ : IsIntegral ℤ (t*A)) (h₂ : IsIntegral ℤ (t*D)) (h₃ : IsIntegral ℤ (t*C))
    {M : ℝ} (hM : ∀ σ : K →+* ℂ, ‖σ ((t*D)^2 - 4*(t*A)*(t*C))‖ ≤ M ∧
      ‖σ (2*(t*A))‖ + ‖σ (t*D)‖ ≤ M)
    (Q : K) (hr : 0 ≤ (A*Q).val) {m : ℕ} {S : Finset ℕ}
    (hS : ∀ k : S, (k.val : ℝ) ≤ 2^m ∧ ∃ b : K,
      A*k.val^2 + D*k.val + C = Q*b^2) :
    Pell (Module.finrank ℚ K * 2) m M S := by
  obtain ⟨E,hE,hF,f,z,hd,hz⟩ := quadratic_extension (A*Q) hr
  choose b hb using fun k => (hS k).2
  let L := 2*(t*A)
  let c := (t*D)^2 - 4*(t*A)*(t*C)
  let u := fun k : S => f (L*k.val + t*D)
  let v := fun k : S => 2*f (t*b k)*z
  have he (k : S) : u k ^ 2 - v k ^ 2 = f c := by
    unfold u v
    rw [mul_pow,hz,← map_ofNat f 2,← map_mul,← map_pow,← map_pow,← map_mul,← map_sub]
    apply congrArg f
    have h := hb k
    unfold L c
    linear_combination 4*t^2*A*h
  refine ⟨E,hE,hF,hd,u,v,f c,(map_ne_zero f).mpr hc,?_,?_,?_⟩
  · intro i j hij
    have heq := add_right_cancel (f.injective hij)
    have hL : L ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero ht hA)
    exact Subtype.ext (Nat.cast_injective (R := K) (mul_left_cancel₀ hL heq))
  · intro k
    have htwo : IsIntegral ℤ (2:K) := by simpa using (isIntegral_natCast (B := K) 2)
    have hi : IsIntegral ℤ (u k) :=
      IsIntegral.map f.toRatAlgHom (((htwo.mul h₁).mul (isIntegral_natCast _)).add h₂)
    have hi' : IsIntegral ℤ (f c) := by
      have h4 : IsIntegral ℤ (4:K) := by simpa using (isIntegral_natCast (B := K) 4)
      exact IsIntegral.map f.toRatAlgHom ((h₂.pow 2).sub ((h4.mul h₁).mul h₃))
    refine ⟨hi,IsIntegral.of_pow (by norm_num : 0 < 2) ?_,he k⟩
    rw [show v k ^ 2 = u k ^ 2 - f c by rw [← he k,sub_sub_cancel]]
    exact (hi.pow 2).sub hi'
  · intro σ
    let τ := σ.comp f
    refine ⟨(hM τ).1,?_⟩
    intro k
    change ‖τ (L*k.val + t*D)‖ ≤ _
    rw [map_add,map_mul,map_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hM τ).2 (by positivity))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hS k).1 (norm_nonneg _))
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num)))

namespace Target
variable (U : Target n)

theorem F_pos (k : ℕ) : 0 < (U.F k).val := by
  rw [U.value,Target.P]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero U.x_ne) (sq_nonneg _)

theorem disc_ne : U.D^2 - 4*U.A*U.C ≠ 0 := by
  intro h
  have hh := congrArg (ground n).subtype h
  simp only [map_sub,map_pow,map_mul,map_ofNat,map_zero,Subfield.subtype_apply,
    U.av,U.dv,U.cv] at hh
  have hneg : 0 < 4*(U.c*U.x)^2*U.x^2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero U.c_ne U.x_ne)))
      (sq_pos_of_ne_zero U.x_ne)
  linarith only [hh,hneg]

open scoped Classical in
def hits (m : ℕ) (Q : ℝ) : Finset ℕ := (Finset.range (2^m+1)).filter
  fun k : ℕ => ∃ b : ground n, U.P k = Q*b.val^2

theorem mem_hits {m k : ℕ} {Q : ℝ} :
    k ∈ U.hits m Q ↔ k ≤ 2^m ∧ ∃ b : ground n, U.P k = Q*b.val^2 := by
  classical
  simp only [hits,mem_filter,mem_range,Nat.lt_succ_iff]

/-- Uniform in the representative, even if it varies with the dyadic
cutoff. In the nonempty case it automatically belongs to the field. -/
theorem class_count :
    ∃ H : ℕ, 0 < H ∧ ∀ m : ℕ, ∀ Q : ℝ,
      (U.hits m Q).card ≤ ((2*m+1)*H)^(Module.finrank ℚ (ground n)*2) := by
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := denominators U.A U.D U.C
  have hd : (t*U.D)^2 - 4*(t*U.A)*(t*U.C) ≠ 0 := by
    rw [show (t*U.D)^2 - 4*(t*U.A)*(t*U.C) = t^2*(U.D^2 - 4*U.A*U.C) by ring]
    exact mul_ne_zero (pow_ne_zero 2 ht) U.disc_ne
  obtain ⟨M,hM,hm⟩ := height (2*(t*U.A)) (t*U.D) ((t*U.D)^2 - 4*(t*U.A)*(t*U.C))
  obtain ⟨H,hH,hbox⟩ := box_count M hM
  refine ⟨H,hH,fun m Q => ?_⟩
  rcases (U.hits m Q).eq_empty_or_nonempty with he|⟨k,hk⟩
  · simp [he]
  obtain ⟨b,hb⟩ := (U.mem_hits.mp hk).2
  rw [← U.value] at hb
  have hq : 0 < Q := pos_of_mul_pos_left ((U.F_pos _).trans_eq hb) (sq_nonneg _)
  have hb' : b.val^2 ≠ 0 := by
    intro he
    rw [he,mul_zero] at hb
    exact (U.F_pos k).ne' hb
  have hmem : Q ∈ ground n := by
    rw [← (div_eq_iff hb').mpr hb]
    exact (ground n).div_mem (U.F k).property ((ground n).pow_mem b.property 2)
  refine hbox _ m (U.hits m Q) (pell_of_square U.A U.D U.C t U.leading ht hd h₁ h₂ h₃ hm
    ⟨Q,hmem⟩ (mul_nonneg U.pos.le hq.le) ?_)
  intro i
  obtain ⟨hi,w,hw⟩ := U.mem_hits.mp i.property
  refine ⟨by exact_mod_cast hi,w,?_⟩
  apply Subtype.ext
  rw [← U.value] at hw
  exact hw.trans (show Q*w.val^2 = ((⟨Q,hmem⟩ : ground n)*w^2).val by
    rw [Subfield.coe_mul,show (w^2).val = w.val^2 from map_pow (ground n).subtype w 2])

end Target

end Compression
end Polygon
