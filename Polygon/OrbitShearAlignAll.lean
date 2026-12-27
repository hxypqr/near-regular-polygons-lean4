import Polygon.OrbitShearAlignCatalog
import Polygon.OrbitShearAlignBlock
import Polygon.OrbitShearAlignOrdered
import Polygon.OrbitShearAlignEnum

/-! # The exhaustive physical family contains a surviving placement

Use labels in their original order. The first two successive intervals
follow edges with positive step, and the last label closes the two strings. -/
noncomputable section
namespace Polygon.Transfer.Shear.IntegerStrings
open OrbitMark OrbitMark.Closing Finset Order
variable {n d : ℕ} [NeZero n] {A : Piece n → Prop} {R : Body}
    {hn : 3 ≤ n} {hR : Regular n R}

theorem of_all (h₅ : 5 ≤ n) (hd : 0 < d) (F : Fin (4*(d*n)+3) → Label n A)
    (hc : (F (Fin.last (4*(d*n)+2))).chord = true)
    (hside : ∀ i, i ≠ Fin.last (4*(d*n)+2) → (F i).chord = false)
    (hs : ∀ i, i ≠ Fin.last (4*(d*n)+2) → (F i).Strip hn)
    (hw : ∀ {k : ℕ} (D : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3)))
      (hk : 0 < k) (hg : ∀ i, (D i).legal F), Function.Injective D →
      (∀ O, O.legal F → ∃ i, D i = O) → IntegerTwists hn hR F D h₅
        (by have : 0 < d*n := by positivity
            omega) hk hg) :
    Nonempty (IntegerStrings hn hR d (F (Fin.last (4*(d*n)+2))).b
      (F (Fin.last (4*(d*n)+2))).j (F (Fin.last (4*(d*n)+2))).word) := by
  have hp : 0 < d*n := by positivity
  have hL := standard_legal (dvd_mul_left n d) hc hside
  obtain ⟨k,D,hk,hg,hinj,he⟩ := Order.enumerate F ⟨_,hL⟩
  obtain ⟨i,hi⟩ := he _ hL
  let z := Fin.last (4*(d*n)+2)
  let U := block (4*(d*n)+3) 0 (d*n)
  let T := block (4*(d*n)+3) (2*(d*n)+1) (d*n)
  have hout : z ∉ U ∪ T := by
    simp only [z,U,T,mem_union,in_block,Fin.val_last]
    omega
  have hdis : Disjoint U T := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [U,T,in_block] at hj hj'
    omega
  have hfull : insert z (U ∪ T) = univ := by
    ext j
    simp only [mem_univ,iff_true,mem_insert,mem_union,U,T,in_block,z,Fin.ext_iff,Fin.val_last]
    omega
  have hne (j) (hj : j ∈ U ∪ T) : j ≠ z := by rintro rfl;contradiction
  have hboth (j) (hj : j ∈ U ∪ T) :
      (F j).chord = false ∧ (D i).cyclic.sign j = false := by
    rw [hi]
    exact ⟨hside j (hne j hj),standard_sign (hside j (hne j hj))⟩
  have hid : (D i).lab = Equiv.refl _ := by rw [hi];rfl
  obtain ⟨o',E',w',J,hw'⟩ := surviving_block (F:=F) i hid 0 (d*n) (by omega)
    (fun j hj => hboth j (mem_union_left _ hj))
  obtain ⟨o,E,w,H,hw₀⟩ := surviving_block (F:=F) i hid (2*(d*n)+1) (d*n) (by omega)
    (fun j hj => hboth j (mem_union_right _ hj))
  have hsense : (D i).sense z U = false := by
    have hnext := (D i).next z
    rw [hid,Equiv.refl_apply,Equiv.refl_apply,last_step] at hnext
    have hz : (0 : Fin (4*(d*n)+3)) ∈ U := by simp [U]
    rw [sense,hnext,Equiv.symm_apply_apply,if_pos hz,hi]
    rfl
  exact ⟨{ m := 4*(d*n)+3, r := 4*(d*n)+3, k := k, A := A, F := F, D := D,
           high := h₅, count := hk, size := by omega
           legal := hg, twists := hw D hk hg hinj he, U := U, T := T, z := z,
           E := E, E' := E', w := w, w' := w', o := o, o' := o',
           first := J, second := H, room := by omega
           disjoint := hdis, outside := hout, full := hfull, chord := hc,
           vertex := rfl, word := rfl, index := rfl,
           occurs := ⟨i,mul_ne_zero hw' hw₀,hsense⟩,
           strip := fun j hj => hs j (hne j hj) }⟩

end Polygon.Transfer.Shear.IntegerStrings

