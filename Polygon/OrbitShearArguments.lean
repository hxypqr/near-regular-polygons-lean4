import Polygon.OrbitShearDirection
import Polygon.OrbitShearLeaf

/-! Physical arguments of every dihedral copy and every reversal.
For a reflected span-two chord we choose the representative below
zero of the shifted formal angle. This makes both sign corrections
literal equalities before using periodicity. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n : ℕ} [NeZero n] {A : Piece n → Prop} {ι : Type}

def sign (flip rev : Bool) := xor flip rev

def xArg (n : ℕ) (chord flip rev : Bool) (u : ℝ) :=
  if chord then
    if rev then (if flip then u-1/2 else u+M n-1/2)
    else (if flip then u-M n+1/2 else u+1/2)
  else depart n (sign flip rev) u

def yArg (n : ℕ) (chord flip rev : Bool) (u : ℝ) :=
  if chord then
    if rev then (if flip then u-M n+1/2 else u+1/2)
    else (if flip then u-1/2 else u+M n-1/2)
  else arrive n (sign flip rev) u

def negate (chord flip rev : Bool) := if chord then flip else sign flip rev

def units (n : ℕ) (t : ℝ) := t/(2*π/n)

def complement (n : ℕ) (b : Bool) (t : ℝ) := if b then wedge n - t else t

lemma arg_formula (chord flip rev : Bool) (t : ℝ) :
    let x := departure n chord t
    let y := arrival n chord t
    let s := negate chord flip rev
    complement n flip (if rev then y else x) =
      flipArg (if !chord then !s else s) (2*π/n*xArg n chord flip rev (units n t)) ∧
    complement n flip (if rev then x else y) =
      flipArg s (2*π/n*yArg n chord flip rev (units n t)) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  cases chord <;> cases flip <;> cases rev <;>
    simp [departure,arrival,initial,Twist.angle,negate,xArg,yArg,units,complement,sign,
      depart,arrive,wedge,M,flipArg] <;>
    constructor <;> field_simp <;> ring

lemma relabel_angle (hn : 5 ≤ n) (i : Fin n) {t L : ℝ} (ht : t ∈ Set.Ioo 0 (wedge n))
    (hl : 0 < L) (g : DihedralGroup n) :
    InnerProductGeometry.angle (side (perm g i)) (ortho g (L • turn t (side i))) =
      complement n (mirrorFlag g) t := by
  have hm : complement n (mirrorFlag g) t ∈ Set.Ioo 0 (wedge n) := by
    unfold complement
    split
    · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    exact ht
  rw [map_smul,reflected_direction hn]
  exact turn_angle_eq hn _ hm hl

theorem Selection.arguments (hn : 5 ≤ n) (S : Selection n A ι) {i : ι} {p : Leg n}
    {g : DihedralGroup n} {rev : Bool} (hc : Copy (S.leg i) p g rev) :
    let c := (S.F i).chord
    let f := mirrorFlag g
    let s := negate c f rev
    let u := units n (S.t i)
    InnerProductGeometry.angle (side p.start) (outgoing p) =
      flipArg (if !c then !s else s) (2*π/n*xArg n c f rev u) ∧
    InnerProductGeometry.angle (side p.finish) (incoming p) =
      flipArg s (2*π/n*yArg n c f rev u) := by
  have hr := ((S.F i).fits _ (S.pos i)).rays hn (S.pos i) (S.F i).positive (S.F i).winding
  have ht := fit_range hn (shiftAngle_range hn (S.pos i) (S.F i).positive (S.F i).chord) (S.F i).chord
  have hl := ((S.F i).root hn (S.a i)).1
  change outgoing (S.leg i) = _ ∧ incoming (S.leg i) = _ at hr
  have hu := arg_formula (n:=n) (S.F i).chord (mirrorFlag g) rev (S.t i)
  dsimp only
  rw [hc.start,hc.finish,(hc.rays hn).1,(hc.rays hn).2,hr.1,hr.2]
  unfold Selection.leg
  unfold Label.len at hl
  cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] at hu ⊢ <;>
    rw [relabel_angle hn _ ht.1 hl,relabel_angle hn _ ht.2 hl] <;> exact hu

end Polygon.Transfer.Shear
