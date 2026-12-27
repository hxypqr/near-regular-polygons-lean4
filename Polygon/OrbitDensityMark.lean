import Polygon.OrbitDensityMarkOrder

/-! # Multiplicity of each physical cyclic leg list in a complete enumeration -/
noncomputable section
namespace Polygon.Transfer.Shear.Mark
open OrbitMark
open scoped Classical Fin.CommRing
variable {n r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

variable (hn : 5 ≤ n) (S : Selection n A (Fin r)) (O : Fin k → Order n r (Fin r))

def Cyclic (i i' : Fin k) : Prop :=
  ∃ j : Fin r, ∀ t, (O i').lab t = (O i).lab (t+j) ∧
    (O i').legs hn S t = (O i).legs hn S (t+j)

omit [NeZero r] in
lemma cyclic_iff (i i' : Fin k) :
    Cyclic hn S O i i' ↔ ∃ j : Fin r, ∀ t, (O i').legs hn S t = (O i).legs hn S (t+j) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,fun t => (hj t).2⟩
  rintro ⟨j,hj⟩
  refine ⟨j,fun t => ⟨?_,hj t⟩⟩
  by_contra h
  have he : (S.leg ((O i').lab t)).length 0 = (S.leg ((O i).lab (t+j))).length 0 := by
    rw [← ((O i').isCopy hn S t).length hn,← ((O i).isCopy hn S (t+j)).length hn,hj]
  apply S.dis h
  refine ⟨1,?_⟩
  change (S.leg ((O i').lab t)).length 0 ^ 2 = (S.leg ((O i).lab (t+j))).length 0 ^ 2 * (1:ℝ)^2
  rw [he,one_pow,mul_one]

lemma reflexive (i : Fin k) : Cyclic hn S O i i :=
  (cyclic_iff hn S O _ _).mpr ⟨0,fun _ => by rw [add_zero]⟩

lemma symmetric {i i' : Fin k} (h : Cyclic hn S O i i') : Cyclic hn S O i' i := by
  obtain ⟨j,hj⟩ := (cyclic_iff hn S O _ _).mp h
  refine (cyclic_iff hn S O _ _).mpr ⟨-j,fun t => ?_⟩
  rw [hj,neg_add_cancel_right]

lemma transitive {i i' i'' : Fin k} (h : Cyclic hn S O i i') (h' : Cyclic hn S O i' i'') :
    Cyclic hn S O i i'' := by
  obtain ⟨j,hj⟩ := (cyclic_iff hn S O _ _).mp h
  obtain ⟨j',hj'⟩ := (cyclic_iff hn S O _ _).mp h'
  refine (cyclic_iff hn S O _ _).mpr ⟨j'+j,fun t => ?_⟩
  rw [hj',hj,add_assoc]

lemma equivalence : Equivalence (Cyclic hn S O) :=
  ⟨reflexive hn S O,symmetric hn S O,transitive hn S O⟩

variable (hg : ∀ i, (O i).legal S.F) (hc : Core.Complete S.F O) (i : Fin k)

include hg hc

/-- Every shift and choice of stabilizing motions occurs, and its index is unique. -/
theorem enumerate :
    ∃ f : Choices hn S → {i' // Cyclic hn S O i i'}, Function.Bijective f ∧
      ∀ p, O (f p).val = mark hn S (O i) p := by
  choose g eg using fun p => hc.2 _ (legal_mark hn S (O i) (hg i) p)
  let f : Choices hn S → {i' // Cyclic hn S O i i'} := fun p =>
    ⟨g p,show Rotated hn S (O i) (O (g p)) by rw [eg];exact rotated_mark hn S _ _⟩
  refine ⟨f,⟨?_,?_⟩,eg⟩
  · intro p q h
    exact mark_injective hn S (O i)
      ((eg p).symm.trans ((congrArg (fun u => O u.val) h).trans (eg q)))
  intro j
  obtain ⟨p,hp⟩ := mark_surjective hn S (O i) (V:=O j.val) j.property
  exact ⟨p,Subtype.ext (hc.1 ((eg p).trans hp))⟩

theorem card :
    (Finset.univ.filter (Cyclic hn S O i)).card = multiplicity hn S := by
  obtain ⟨f,h,_⟩ := enumerate hn S O hg hc i
  rw [← Fintype.card_subtype,← Fintype.card_congr (Equiv.ofBijective f h)]
  simp only [Choices,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi,multiplicity]

end Polygon.Transfer.Shear.Mark
