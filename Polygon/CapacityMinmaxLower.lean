import Polygon.CapacityMaximum
import Polygon.CapacityTrials

/-! An admissible (n+1)-dimensional smooth subspace always has a
nonzero direction orthogonal to n previously chosen gradients. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Maximal Set Module
open scoped RealInnerProductSpace

variable {K : Body} {n : ℕ} {a : ℝ}

lemma perpendicular (v : Fin n → space K) (ha : admissible K n a) :
    ∃ x, Perp v x ∧ x ≠ 0 ∧ ‖x‖^2 ≤ a * ‖inclusion K x‖^2 := by
  obtain ⟨V,hV,hfin,h⟩ := ha
  have hs : V ≤ functions K := fun u hu => ⟨⟨(h u hu).1,(h u hu).2.1⟩,(h u hu).2.2.1⟩
  let L := (trial K).comp (Submodule.inclusion hs)
  let D : V →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (v i)).toLinearMap.comp L
  have hd : LinearMap.ker D ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi,Fintype.card_fin,hfin]; omega)
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  refine ⟨L u,fun i => congrFun (LinearMap.mem_ker.mp hu) i,?_,?_⟩
  · exact trial_ne (fun hh => hne (Submodule.inclusion_injective hs
      (hh.trans (map_zero _).symm)))
  unfold L
  rw [LinearMap.comp_apply,trial_energy,trial_mass]
  exact (h u.val u.property).2.2.2

private lemma normalize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Fin n → E} {x : E} (hx : Perp v x) (hn : x ≠ 0) :
    ∃ y, Perp v y ∧ ‖y‖ = 1 := by
  have hp := norm_pos_iff.mpr hn
  refine ⟨‖x‖⁻¹ • x,fun i => ?_,?_⟩
  · rw [real_inner_smul_right,hx i,mul_zero]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem unit_direction (K : Body) (n : ℕ) (v : Fin n → space K) :
    ∃ x, Perp v x ∧ ‖x‖ = 1 := by
  obtain ⟨a,ha⟩ := Trials.exists_admissible K n
  obtain ⟨x,hx,hn,_⟩ := perpendicular v ha
  exact @normalize n (space K) _ (Submodule.innerProductSpace _) v x hx hn

theorem lower {v : Fin n → space K} {w : space K} (h : Best (inclusion K) v w)
    (hp : 0 < ‖inclusion K w‖^2) :
    (‖inclusion K w‖^2)⁻¹ ≤ eigen K n := by
  apply le_csInf (show {a | admissible K n a}.Nonempty from Trials.exists_admissible _ _)
  intro a ha
  obtain ⟨x,hx,hne,he⟩ := perpendicular v ha
  have hu := he.trans (mul_le_mul_of_nonneg_left (h.2.2 x hx) (admissible_nonneg ha))
  rw [← mul_assoc] at hu
  rw [inv_le_iff_one_le_mul₀ hp]
  exact (le_mul_iff_one_le_left (sq_pos_of_pos (norm_pos_iff.mpr hne))).mp hu

end Polygon.Capacity.Dirichlet
