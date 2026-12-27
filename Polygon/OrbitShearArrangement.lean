import Polygon.OrbitShearArguments
import Polygon.OrbitShearMoving

/-! Reindex a labelled collection of actual reflection words without
identifying equal lengths. The angles below depend on the labels, their
symmetries and reversals, and the free angular variables only. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Finset Module OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms

variable {n r : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
  {ι : Type} [Fintype ι]

structure Order (n r : ℕ) (ι : Type) where
  lab : Fin r ≃ ι
  symm : ι → DihedralGroup n
  rev : ι → Bool

namespace Order
variable (O : Order n r ι)

def cyclic : CyclicArms ι r where
  pos := O.lab.symm.trans (ZMod.finEquiv r).toEquiv
  sign i := Shear.sign (mirrorFlag (O.symm i)) (O.rev i)

omit [NeZero n] [Fintype ι] in
lemma next (j : Fin r) : O.cyclic.pos (O.lab j) + 1 = O.cyclic.pos (O.lab (j+1)) := by
  simp [cyclic]

def x (c : ι → Bool) (t : ι → ℝ) (i : ι) :=
  xArg n (c i) (mirrorFlag (O.symm i)) (O.rev i) (units n (t i))
def y (c : ι → Bool) (t : ι → ℝ) (i : ι) :=
  yArg n (c i) (mirrorFlag (O.symm i)) (O.rev i) (units n (t i))

def factor (c : ι → Bool) (t : ι → ℝ) (e : ι × ι) :=
  if O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2 then
    -diffraction n (2*π/n*O.y c t e.1) (2*π/n*O.x c t e.2) else 1

def Realizes (S : Selection n A ι) (C : Circuit n r) : Prop :=
  ∀ j, Copy (S.leg (O.lab j)) (C.legs j) (O.symm (O.lab j)) (O.rev (O.lab j))

variable {O} {S : Selection n A ι} {C : Circuit n r}

def Realizes.arrangement (h : O.Realizes S C) (hn : 5 ≤ n) :
    S.data.Arrangement C where
  order := O.cyclic
  lab := O.lab
  next := O.next
  length j := (h j).length hn
  hits j := (h j).hits
  x := O.x (fun i => (S.F i).chord) S.t
  y := O.y (fun i => (S.F i).chord) S.t
  neg i := negate (S.F i).chord (mirrorFlag (O.symm i)) (O.rev i)
  incoming j := by
    have hj := C.joins (j+1)
    rw [add_sub_cancel_right] at hj
    rw [alpha,add_sub_cancel_right,← hj]
    exact (S.arguments hn (h j)).2
  outgoing j := (S.arguments hn (h j)).1

omit [Fintype ι] in
theorem Realizes.factors (h : O.Realizes S C) (hn : 5 ≤ n) :
    (h.arrangement hn).factor = O.factor (fun i => (S.F i).chord) S.t := rfl

theorem Realizes.weight (h : O.Realizes S C) (hn : 5 ≤ n) :
    C.W = S.data.constant * ∏ e, O.factor (fun i => (S.F i).chord) S.t e :=
  (h.arrangement hn).physical_weight

end Order
end Polygon.Transfer.Shear
