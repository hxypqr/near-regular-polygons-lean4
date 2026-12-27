import Polygon.OrbitShearArrangement

/-! Any signed ordering whose endpoints agree gives a genuine
Circuit. Both relative sheets are strict by square-class separation. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark
variable {n r : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
  {ι : Type}

def instanceLeg (hn : 5 ≤ n) (p : Leg n) (g : DihedralGroup n) (rev : Bool) : Leg n where
  start := perm g (if rev then p.finish else p.start)
  finish := perm g (if rev then p.start else p.finish)
  word := (if rev then p.word.reverse else p.word).map (edge g)
  nonzero := by
    rw [unfold_copy hn,point_zero,← ortho_vertex]
    apply (ortho g).injective.ne
    cases rev with
    | false => simpa only [Bool.false_eq_true,if_false,point_zero] using p.nonzero
    | true =>
      simp only [if_true]
      rw [← point_zero p.finish,← sub_ne_zero]
      change incoming p ≠ 0
      exact norm_ne_zero_iff.mp ((incoming_norm (by omega) p).trans_ne (length_ne p))

lemma instance_copy (hn : 5 ≤ n) (p : Leg n) (g : DihedralGroup n) (rev : Bool) :
    Copy p (instanceLeg hn p g rev) g rev := ⟨rfl,rfl,rfl⟩

lemma Copy.interior (hn : 5 ≤ n) {p q : Leg n} {g : DihedralGroup n} {rev : Bool}
    (hc : Copy p q g rev) {L x y : ℝ} (hl : 0 < L)
    (ho : outgoing p = L • turn x (side p.start)) (hi : incoming p = L • turn y (side p.finish))
    (hx : x ∈ Set.Ioo 0 (wedge n)) (hy : y ∈ Set.Ioo 0 (wedge n)) :
    InteriorEnds q := by
  have ht (s : ℝ) (hs : s ∈ Set.Ioo 0 (wedge n)) :
      complement n (mirrorFlag g) s ∈ Set.Ioo 0 (wedge n) := by
    unfold complement
    split
    · exact ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
    exact hs
  rw [InteriorEnds,hc.start,hc.finish,(hc.rays hn).1,(hc.rays hn).2,ho,hi]
  cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    rw [relabel_angle hn _ hx hl,relabel_angle hn _ hy hl]
  · exact ⟨ht _ hx,ht _ hy⟩
  exact ⟨ht _ hy,ht _ hx⟩

lemma Selection.interior (hn : 5 ≤ n) (S : Selection n A ι) {p : Leg n}
    {i : ι} {g : DihedralGroup n} {rev : Bool} (hc : Copy (S.leg i) p g rev) :
    InteriorEnds p := by
  have hr := ((S.F i).fits _ (S.pos i)).rays hn (S.pos i) (S.F i).positive (S.F i).winding
  have ht := fit_range hn (shiftAngle_range hn (S.pos i) (S.F i).positive (S.F i).chord) (S.F i).chord
  exact hc.interior hn ((S.F i).root hn (S.a i)).1 hr.1 hr.2 ht.1 ht.2

namespace Order

variable (O : Order n r ι)

def legal (F : ι → Label n A) :=
  ∀ j, let i := O.lab (j-1)
       let l := O.lab j
       perm (O.symm i) (if O.rev i then (F i).j else stop (F i).chord (F i).j) =
         perm (O.symm l) (if O.rev l then stop (F l).chord (F l).j else (F l).j)

def legs (hn : 5 ≤ n) (S : Selection n A ι) (j : Fin r) :=
  instanceLeg hn (S.leg (O.lab j)) (O.symm (O.lab j)) (O.rev (O.lab j))

omit [NeZero r] in
lemma isCopy (hn : 5 ≤ n) (S : Selection n A ι) (j : Fin r) :
    Copy (S.leg (O.lab j)) (O.legs hn S j) (O.symm (O.lab j)) (O.rev (O.lab j)) :=
  instance_copy _ _ _ _

lemma joins (hn : 5 ≤ n) (S : Selection n A ι) (hl : O.legal S.F) (j : Fin r) :
    (O.legs hn S (j-1)).finish = (O.legs hn S j).start := by
  have hh (i : ι) : (S.leg i).finish = stop (S.F i).chord (S.F i).j ∧
      (S.leg i).start = (S.F i).j :=
    ⟨((S.F i).fits _ (S.pos i)).finish,((S.F i).fits _ (S.pos i)).start⟩
  rw [(O.isCopy hn S _).finish,(O.isCopy hn S _).start,(hh _).1,(hh _).2,(hh _).1,(hh _).2]
  exact hl j

def instantiate (hn : 5 ≤ n) (hr : 3 ≤ r) (S : Selection n A ι) (hl : O.legal S.F) :
    Circuit n r :=
  circuit hn hr (O.legs hn S) (O.joins hn S hl) (fun j => S.interior hn (O.isCopy hn S j))
    (by
      intro j l hj
      dsimp only
      rw [(O.isCopy hn S j).length hn,(O.isCopy hn S l).length hn]
      exact S.dis (O.lab.injective.ne hj))

lemma realizes (hn : 5 ≤ n) (hr : 3 ≤ r) (S : Selection n A ι) (hl : O.legal S.F) :
    O.Realizes S (O.instantiate hn hr S hl) := O.isCopy hn S

end Order
end Polygon.Transfer.Shear
