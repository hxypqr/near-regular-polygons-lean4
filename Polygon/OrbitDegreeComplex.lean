import Polygon.OrbitFinite

/-! # Passing between real and complex orbit sums -/

noncomputable section
namespace Polygon
namespace Dihedral
open Finset OrbitMetric

variable {V : Type} (S : Subalgebra ℝ (V → ℝ))

def extend : Subalgebra ℝ (V → ℂ) where
  carrier := {f | (fun x => (f x).re) ∈ S ∧ (fun x => (f x).im) ∈ S}
  algebraMap_mem' c := ⟨S.algebraMap_mem c,by
    change (fun _ => (c:ℂ).im) ∈ S
    exact S.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨S.add_mem ha hc,S.add_mem hb hd⟩
  mul_mem' := by
    rintro f g ⟨ha,hb⟩ ⟨hc,hd⟩
    constructor
    · simp only [Pi.mul_apply,Complex.mul_re]
      exact S.sub_mem (S.mul_mem ha hc) (S.mul_mem hb hd)
    · simp only [Pi.mul_apply,Complex.mul_im]
      exact S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc)

theorem triangle {f g h : V → ℂ} (ha : f+g ∈ extend S) (hb : f+h ∈ extend S)
    (hc : g+h ∈ extend S) : f ∈ extend S := by
  have hz := (extend S).sub_mem ((extend S).add_mem ha hb) hc
  rw [show f+g+(f+h)-(g+h) = (2:ℝ) • f by rw [two_smul];abel] at hz
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using (extend S).smul_mem hz (2:ℝ)⁻¹

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type}

theorem product_degree (L : I → V →ₗ[ℝ] ℂ) (s : Finset I) :
    Grid.Degree s.card (fun x => (∏ i ∈ s, L i x).re) ∧
    Grid.Degree s.card (fun x => (∏ i ∈ s, L i x).im) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact ⟨.const _ _,.const _ _⟩
  | @insert a s ha ih =>
    let R := Complex.reCLM.toLinearMap.comp (L a)
    let J := Complex.imCLM.toLinearMap.comp (L a)
    simp only [prod_insert ha,card_insert_of_notMem ha,Complex.mul_re,Complex.mul_im]
    constructor
    · simp only [sub_eq_add_neg]
      have h := Grid.Degree.add (.mul R ih.1) (.scale (-1) (.mul J ih.2))
      simp only [neg_one_mul] at h
      exact h
    · exact .add (.mul R ih.2) (.mul J ih.1)

end Dihedral
end Polygon
