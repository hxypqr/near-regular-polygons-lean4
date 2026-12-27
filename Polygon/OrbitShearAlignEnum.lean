import Polygon.OrbitShearInstantiate

/-! # Enumerating all legal cyclic placements, without identifying equal labels -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
variable {n m : ℕ} [NeZero n] [NeZero m] {A : Piece n → Prop}

theorem enumerate (F : Fin m → Label n A) (h : ∃ O : Order n m (Fin m), O.legal F) :
    ∃ (k : ℕ) (D : Fin k → Order n m (Fin m)), 0 < k ∧
      (∀ i, (D i).legal F) ∧ Function.Injective D ∧ (∀ O, O.legal F → ∃ i, D i = O) := by
  classical
  let code : Order n m (Fin m) → Equiv.Perm (Fin m) × (Fin m → DihedralGroup n) × (Fin m → Bool) :=
    fun O => (O.lab,O.symm,O.rev)
  have hinj : Function.Injective code := by
    rintro ⟨a,b,c⟩ ⟨e,f,g⟩ he
    simp only [code,Prod.mk.injEq] at he
    rw [he.1,he.2.1,he.2.2]
  letI : Finite (Order n m (Fin m)) := Finite.of_injective code hinj
  let U := {O : Order n m (Fin m) // O.legal F}
  letI : Fintype U := Fintype.ofFinite _
  letI : Nonempty U := h.elim (fun O ho => ⟨⟨O,ho⟩⟩)
  let e := (Fintype.equivFin U).symm
  refine ⟨Fintype.card U,fun i => (e i).val,Fintype.card_pos,fun i => (e i).property,?_,?_⟩
  · exact fun _ _ he => e.injective (Subtype.ext he)
  · intro O ho
    exact ⟨e.symm ⟨O,ho⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

end Polygon.Transfer.Shear.Order

