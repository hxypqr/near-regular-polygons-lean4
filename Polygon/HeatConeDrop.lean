import Polygon.HeatConeSlice
import Polygon.HeatConeIdeal

/-! # A finite set of exceptional directions for slicing

Whenever a hyperplane splits the set into two pieces with strictly
larger vanishing ideals, use Noetherian induction on both pieces.
Otherwise the complement of every proper hyperplane section is
polynomially dense. A single nonzero point then suffices to exclude
all hyperplanes containing the whole set. -/

noncomputable section
namespace Polygon.HeatSample
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {d : ℕ}

private def Avoid (S : Set E) (d : ℕ) : Prop :=
  ∃ B : Finset E, (∀ v ∈ B, v ≠ 0) ∧
    ∀ a : E →L[ℝ] ℝ, (∀ v ∈ B, a v ≠ 0) → Thin {v | v ∈ S ∧ a v = 0} d

private lemma no_point (hd : 0 < d) (h : ¬∃ v ∈ S, v ≠ 0) : Avoid S d := by
  refine ⟨∅,by simp,fun _ _ L => ⟨X ⟨0,hd⟩,X_ne_zero _,fun v hv => ?_⟩⟩
  have hz : v = 0 := Classical.byContradiction fun he => h ⟨v,hv.1,he⟩
  rw [eval_X,hz,map_zero]

private lemma combine {T U : Set E} (hT : Avoid T d) (hU : Avoid U d)
    (h : S ⊆ T ∪ U) : Avoid S d := by
  classical
  obtain ⟨B,hB,hb⟩ := hT
  obtain ⟨C,hC,hc⟩ := hU
  refine ⟨B ∪ C,?_,fun a ha => ?_⟩
  · exact fun v hv => (Finset.mem_union.mp hv).elim (hB v) (hC v)
  have ht := hb a (fun v hv => ha v (Finset.mem_union.mpr (.inl hv)))
  have hu := hc a (fun v hv => ha v (Finset.mem_union.mpr (.inr hv)))
  refine (ht.union hu).mono ?_
  intro v hv
  exact (h hv.1).imp (fun x => ⟨x,hv.2⟩) (fun x => ⟨x,hv.2⟩)

variable [FiniteDimensional ℝ E]

private lemma induction_drop (hd : 0 < d) (I : Ideal (CoordinateRing E)) :
    ∀ S : Set E, vanish S = I → Thin S (d+1) → Avoid S d := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    intro S he h
    subst I
    by_cases hnon : ∃ v ∈ S, v ≠ 0
    · obtain ⟨v,hv,hne⟩ := hnon
      by_cases hs : ∃ a : E →L[ℝ] ℝ, a v ≠ 0 ∧
          ¬vanish {x | x ∈ S ∧ a x ≠ 0} ≤ vanish S
      · obtain ⟨a,ha,he⟩ := hs
        let T := {x | x ∈ S ∧ a x = 0}
        let U := {x | x ∈ S ∧ a x ≠ 0}
        have hT : vanish S < vanish T := vanish_strict hv ha
        have hU : vanish S < vanish U :=
          lt_iff_le_not_ge.mpr ⟨vanish_anti fun _ hx => hx.1,he⟩
        refine combine (ih _ hT T rfl (h.mono fun _ hx => hx.1))
          (ih _ hU U rfl (h.mono fun _ hx => hx.1)) ?_
        intro x hx
        exact (eq_or_ne (a x) 0).imp (fun e => ⟨hx,e⟩) (fun e => ⟨hx,e⟩)
      · refine ⟨{v},by simpa using hne,fun a ha => h.slice a ?_⟩
        have hdense : vanish {x | x ∈ S ∧ a x ≠ 0} ≤ vanish S :=
          Classical.byContradiction fun hbad => hs ⟨a,ha v (by simp),hbad⟩
        exact fun F q hq => vanish_extend hdense F q fun _ hx => hq _ hx.1 hx.2
    · exact no_point hd hnon

theorem Thin.drop (h : Thin S (d+1)) (hd : 0 < d) :
    ∃ B : Finset E, (∀ v ∈ B, v ≠ 0) ∧
      ∀ a : E →L[ℝ] ℝ, (∀ v ∈ B, a v ≠ 0) → Thin {v | v ∈ S ∧ a v = 0} d :=
  induction_drop hd (vanish S) S rfl h

end Polygon.HeatSample
