import Polygon.OrbitBandReplacement
import Polygon.OrbitShearCoreMirror

/-! # Computing the linear part of the developed terminal tile -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark
variable {n : ℕ} [NeZero n]

/-- Sheet and edge offset in a developed tile. -/
inductive Tile (n : ℕ) where
  | positive (i : Fin n)
  | negative (i : Fin n)
  deriving DecidableEq

namespace Tile

def act : Tile n → Plane → Plane
  | positive i, z => shift i z
  | negative i, z => -shift i (reflection z)

def cross (i : Fin n) : Tile n → Tile n
  | positive j => negative (i+i+1-j)
  | negative j => positive (i+i+1-j)

def terminal : List (Fin n) → Tile n
  | [] => positive 0
  | i :: l => cross i (terminal l)

lemma step (i : Fin n) (d : Tile n) (z : Plane) :
    (cross i d).act z = -flip i (d.act z) := by
  cases d with
  | positive j =>
    change -shift _ (reflection z) = -shift (i+i+1) (reflection (shift j z))
    have hr := reflected_shift (-j) z
    rw [neg_neg] at hr
    rw [← hr,shift_add,sub_eq_add_neg]
  | negative j =>
    change shift _ z = -flip i (-shift j (reflection z))
    rw [map_neg,neg_neg,flip,LinearIsometryEquiv.trans_apply,
      reflected_shift j,reflection_twice,shift_add,sub_eq_add_neg]

lemma zero_shift (z : Plane) : shift (0 : Fin n) z = z := by
  apply (shift (0 : Fin n)).injective
  rw [shift_add,add_zero]

theorem develop_linear (hn : 5 ≤ n) (l : List (Fin n)) (z p : Plane) :
    develop l z - develop l p = (terminal l).act (z-p) := by
  induction l with
  | nil => exact (zero_shift _).symm
  | cons i l ih =>
    rw [terminal,step,← ih,develop,Function.comp_apply,Function.comp_apply,
      mirror_eq hn,mirror_eq hn,map_sub]
    abel

def target (c : Bool) (i : Fin n) : Tile n :=
  if c then positive 0 else negative (i+i+1)

lemma fold_linear (hn : 5 ≤ n) (c : Bool) (i : Fin n) (z p : Plane) :
    fold c i z - fold c i p = (target c i).act (z-p) := by
  cases c
  · change reflectSide i 0 z - reflectSide i 0 p = -flip i (z-p)
    rw [mirror_eq hn,mirror_eq hn,map_sub]
    abel
  · exact (zero_shift _).symm

theorem marks {A : Piece n → Prop} {L : Label n A} {a : ℕ} {M : Leg n}
    (hn : 5 ≤ n) (ha : 0 < a) (he : M.finish = stop L.chord L.j)
    (ht : terminal M.word = target L.chord L.j) : SameEnd M (L.leg a) := by
  have h := L.fits a ha
  refine ⟨he.trans h.finish.symm,fun z => ?_⟩
  rw [develop_linear hn,ht,h.frames,h.frames,fold_linear hn]
  simp

end Tile
end Polygon.Transfer.Shear.Core
