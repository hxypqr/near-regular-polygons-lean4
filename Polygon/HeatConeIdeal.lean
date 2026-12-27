import Polygon.HeatCone

/-! # Vanishing ideals for finite-dimensional observation spaces

A single basis fixes a Noetherian polynomial ring for each ambient
space. Substituting any finite collection of linear forms into a
relation yields a member of this same ring. -/

noncomputable section
namespace Polygon.HeatSample
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S T : Set E} {d : ℕ}

abbrev CoordinateRing (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  MvPolynomial (Fin (Module.finrank ℝ E)) ℝ

def vanish (S : Set E) : Ideal (CoordinateRing E) where
  carrier := {p | ∀ v ∈ S, eval ((Module.finBasis ℝ E).equivFun v) p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq v hv
    rw [map_add,hp v hv,hq v hv,add_zero]
  smul_mem' := by
    intro r p hp v hv
    rw [smul_eq_mul,map_mul,hp v hv,mul_zero]

theorem vanish_anti (ht : T ⊆ S) : vanish S ≤ vanish T :=
  fun _ hp v hv => hp v (ht hv)

private def form (a : E →L[ℝ] ℝ) : CoordinateRing E :=
  ∑ i, X i * C (a (Module.finBasis ℝ E i))

private lemma form_eval (a : E →L[ℝ] ℝ) (v : E) :
    eval ((Module.finBasis ℝ E).equivFun v) (form a) = a v := by
  simp only [form,map_sum,map_mul,eval_X,eval_C]
  have h := congrArg a ((Module.finBasis ℝ E).sum_equivFun v)
  simpa only [map_sum,map_smul,smul_eq_mul] using h

private lemma substitute (L : Fin d → E →L[ℝ] ℝ) (p : MvPolynomial (Fin d) ℝ) (v : E) :
    eval ((Module.finBasis ℝ E).equivFun v) (eval₂ C (fun i => form (L i)) p) =
      eval (fun i => L i v) p := by
  rw [eval_eval₂]
  have he : (eval ((Module.finBasis ℝ E).equivFun v)).comp C = RingHom.id ℝ :=
    RingHom.ext fun x => eval_C x
  simp only [form_eval,he]
  rfl

theorem vanish_strict {a : E →L[ℝ] ℝ} {v : E} (hv : v ∈ S) (ha : a v ≠ 0) :
    vanish S < vanish {x | x ∈ S ∧ a x = 0} := by
  refine lt_iff_le_not_ge.mpr ⟨vanish_anti fun _ hx => hx.1,?_⟩
  intro h
  have ht : form a ∈ vanish {x | x ∈ S ∧ a x = 0} := by
    intro x hx
    rw [form_eval,hx.2]
  exact ha ((form_eval a v).symm.trans (h ht v hv))

theorem vanish_extend (h : vanish T ≤ vanish S)
    (L : Fin d → E →L[ℝ] ℝ) (p : MvPolynomial (Fin d) ℝ)
    (ht : ∀ v ∈ T, eval (fun i => L i v) p = 0) :
    ∀ v ∈ S, eval (fun i => L i v) p = 0 := by
  have hm : eval₂ C (fun i => form (L i)) p ∈ vanish T := by
    intro x hx
    rw [substitute,ht x hx]
  intro x hx
  rw [← substitute]
  exact h hm x hx

end Polygon.HeatSample
