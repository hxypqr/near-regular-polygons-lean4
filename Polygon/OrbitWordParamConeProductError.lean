import Polygon.OrbitWordParamConeProduct

/-! # Exact factorization of the alternating image sum and errors in finite products -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


lemma mix_factors {n m : ℕ} [NeZero n] (D : Circuit n (m+1))
    (u : Fin (m+1) → Bool → ℂ) :
    mix D u = (-1:ℂ)^D.hits * ∏ i, (u i false - u i true) := by
  let f := fun i (e : Bool) => (-1:ℂ)^e.toNat * u i e
  have hf (i) : ∑ e : Bool, f i e = u i false - u i true := by
    simp [f,sub_eq_add_neg,add_comm]
  simp_rw [←hf]
  rw [Finset.prod_univ_sum (κ:=fun _ => Bool) (fun _ => Finset.univ) f,Finset.mul_sum]
  simp only [Fintype.piFinset_univ,mix,f,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,pow_add,mul_assoc]

lemma product_error {ι : Type} (s : Finset ι) (M B : ι → ℝ)
    (hm : ∀ i, 0 ≤ M i) (hb : ∀ i, 0 ≤ B i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ f g : ι → ℂ,
      (∀ i, ‖f i‖ ≤ M i) → (∀ i, ‖g i‖ ≤ M i) →
      (∀ i, t * ‖f i - g i‖ ≤ B i) →
      t * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C,hC,h⟩ := ih
    have hP := Finset.prod_nonneg (s:=s) fun j _ => hm j
    have h₁ := hm i
    have h₂ := hb i
    refine ⟨M i*C+B i*∏ j ∈ s, M j,by positivity,fun t ht f g hf hg he => ?_⟩
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    refine (mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _) ht).trans ?_
    rw [←mul_sub,←sub_mul,norm_mul,norm_mul,mul_add,mul_left_comm t ‖f i‖,
      ←mul_assoc t ‖f i-g i‖,norm_prod]
    exact add_le_add (mul_le_mul (hf i) (h t ht f g hf hg he) (by positivity) h₁)
      (mul_le_mul (he i) (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun j _ => hg j)) (by positivity) h₂)


end Polygon.Transfer.NormalForm.Cone
