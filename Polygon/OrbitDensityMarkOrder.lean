import Polygon.OrbitDensityMarkGroup

/-! # A free parametrization of those marked orders giving a rotated leg list -/
noncomputable section
namespace Polygon.Transfer.Shear.Mark
open OrbitMark
open scoped Classical Fin.CommRing
variable {n r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

variable (hn : 5 ≤ n) (S : Selection n A (Fin r)) (U : Order n r (Fin r))

def Rotated (V : Order n r (Fin r)) : Prop :=
  ∃ j : Fin r, ∀ t, V.lab t = U.lab (t+j) ∧ V.legs hn S t = U.legs hn S (t+j)

abbrev Choices := Fin r × ((i : Fin r) → Stabilizer hn (S.leg i))

def placement (i : Fin r) : Motion n := ⟨U.symm i,U.rev i⟩

def mark (p : Choices hn S) : Order n r (Fin r) where
  lab := (Equiv.addRight p.1).trans U.lab
  symm i := (placement U i * (p.2 i).val).g
  rev i := (placement U i * (p.2 i).val).rev

lemma place_mark (p : Choices hn S) (i : Fin r) :
    placement (mark hn S U p) i = placement U i * (p.2 i).val := rfl

lemma on_mark (p : Choices hn S) (t : Fin r) :
    (mark hn S U p).legs hn S t = U.legs hn S (t+p.1) := by
  let i := U.lab (t+p.1)
  change act hn (placement U i * (p.2 i).val) (S.leg i) =
    act hn (placement U i) (S.leg i)
  rw [act_mul,(p.2 i).property]

lemma rotated_mark (p : Choices hn S) : Rotated hn S U (mark hn S U p) :=
  ⟨p.1,fun t => ⟨rfl,on_mark hn S U p t⟩⟩

omit [NeZero n] [NeZero r] in
lemma order_ext {V : Order n r (Fin r)} (hl : ∀ t, U.lab t = V.lab t)
    (hp : ∀ i, placement U i = placement V i) : U = V := by
  have he : U.lab = V.lab := Equiv.ext hl
  have hg : U.symm = V.symm := funext fun i => congrArg Motion.g (hp i)
  have hr : U.rev = V.rev := funext fun i => congrArg Motion.rev (hp i)
  cases U; cases V; congr

lemma mark_injective : Function.Injective (mark hn S U) := by
  intro p q he
  have hl := congrArg (fun V : Order n r (Fin r) => V.lab 0) he
  change U.lab (0+p.1) = U.lab (0+q.1) at hl
  refine Prod.ext (add_left_cancel (U.lab.injective hl)) ?_
  funext i
  have hp := congrArg (fun V => placement V i) he
  exact Subtype.ext (mul_left_cancel (show placement U i * (p.2 i).val =
      placement U i * (q.2 i).val from hp))

lemma mark_surjective {V : Order n r (Fin r)} (h : Rotated hn S U V) :
    ∃ p : Choices hn S, mark hn S U p = V := by
  obtain ⟨j,hj⟩ := h
  have hu (i : Fin r) : act hn (placement V i) (S.leg i) =
      act hn (placement U i) (S.leg i) := by
    obtain ⟨t,ht⟩ := V.lab.surjective i
    have he := (hj t).2
    change act hn (placement V (V.lab t)) (S.leg (V.lab t)) =
      act hn (placement U (U.lab (t+j))) (S.leg (U.lab (t+j))) at he
    rw [← (hj t).1,ht] at he
    exact he
  let f : (i : Fin r) → Stabilizer hn (S.leg i) := fun i =>
    ⟨(placement U i)⁻¹ * placement V i, by
      rw [act_mul,hu,← act_mul,inv_mul_cancel,act_one]⟩
  refine ⟨(j,f),order_ext _ (fun t => (hj t).1.symm) (fun i => ?_)⟩
  rw [place_mark]
  exact mul_inv_cancel_left _ _

lemma legal_iff : U.legal S.F ↔
    ∀ j, (U.legs hn S (j-1)).finish = (U.legs hn S j).start := by
  refine ⟨U.joins hn S,fun h j => ?_⟩
  have hh (i : Fin r) : (S.leg i).finish = stop (S.F i).chord (S.F i).j ∧
      (S.leg i).start = (S.F i).j :=
    ⟨((S.F i).fits _ (S.pos i)).finish,((S.F i).fits _ (S.pos i)).start⟩
  have he := h j
  rw [(U.isCopy hn S _).finish,(U.isCopy hn S _).start,(hh _).1,(hh _).2,(hh _).1,(hh _).2] at he
  exact he

lemma legal_mark (h : U.legal S.F) (p : Choices hn S) : (mark hn S U p).legal S.F := by
  refine (legal_iff hn S _).mpr fun t => ?_
  rw [on_mark,on_mark,show t - 1 + p.1 = t + p.1 - 1 by abel]
  exact U.joins hn S h _

end Polygon.Transfer.Shear.Mark
