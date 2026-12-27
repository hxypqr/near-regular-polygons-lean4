import Polygon.OrbitCyclicProduct
import Polygon.OrbitCyclicParity
import Polygon.OrbitBandPrefix

/-! # From a physical family to the product of labelled angular links

An arrangement records the actual order of the arms in a circuit.
The two sign changes at a reflected chord cancel. A transported side
contributes one change, independent of its direction in the circuit.
All lengths and ordinary reflection counts are inherited from labels.
-/
noncomputable section
namespace Polygon.Transfer
open Real Finset OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms Wave
open scoped Classical

variable {n r k : ℕ} [NeZero n] [NeZero r] {ι : Type} [Fintype ι]

structure LabelData (ι : Type) where
  length : ι → ℝ
  pos : ∀ i, 0 < length i
  hits : ι → ℕ
  side : ι → Bool

namespace LabelData
variable (L : LabelData ι)

def constant : ℝ := (-1:ℝ)^(∑ i, L.hits i) *
  (∏ i, if L.side i then (-1:ℝ) else 1) * (∏ _i : ι, (-1:ℝ)) /
  (∏ i, √(L.length i))

theorem constant_ne : L.constant ≠ 0 := by
  unfold constant
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_) ?_
  · exact prod_ne_zero_iff.mpr fun i _ => by split <;> norm_num
  · exact prod_ne_zero_iff.mpr fun i _ => by norm_num
  · exact prod_ne_zero_iff.mpr fun i _ => (sqrt_pos.mpr (L.pos i)).ne'

structure Arrangement (C : Circuit n r) where
  order : CyclicArms ι r
  lab : Fin r ≃ ι
  next : ∀ j, order.pos (lab j) + 1 = order.pos (lab (j+1))
  length : ∀ j, (C.legs j).length 0 = L.length (lab j)
  hits : ∀ j, (C.legs j).word.length = L.hits (lab j)
  x : ι → ℝ
  y : ι → ℝ
  neg : ι → Bool
  incoming : ∀ j, alpha C.legs (j+1) =
    flipArg (neg (lab j)) (2*π/n * y (lab j))
  outgoing : ∀ j, betaRay C.legs j =
    flipArg (if L.side (lab j) then !(neg (lab j)) else neg (lab j)) (2*π/n * x (lab j))

namespace Arrangement
variable {L : LabelData ι} {C : Circuit n r} (A : L.Arrangement C)

def factor (e : ι × ι) :=
  if A.order.pos e.1 + 1 = A.order.pos e.2 then
    -diffraction n (2*π/n*A.y e.1) (2*π/n*A.x e.2) else 1

omit [Fintype ι] in
theorem selected {a b : ι} {u v : ℝ}
    (ha : A.x a = depart n (A.order.sign a) u ∧ A.y a = arrive n (A.order.sign a) u)
    (hb : A.x b = depart n (A.order.sign b) v ∧ A.y b = arrive n (A.order.sign b) v) :
    A.order.OnSide n A.factor a b u v := by
  simp only [OnSide,factor,edge,ha.1,ha.2,hb.1,hb.2,and_self]

lemma prod_factor :
    ∏ e, A.factor e = (∏ _i : ι, (-1:ℝ)) *
      ∏ j : Fin r, diffraction n (2*π/n*A.y (A.lab j)) (2*π/n*A.x (A.lab (j+1))) := by
  have hrow (j : Fin r) : ∏ b, A.factor (A.lab j,b) =
      -diffraction n (2*π/n*A.y (A.lab j)) (2*π/n*A.x (A.lab (j+1))) := by
    rw [prod_eq_single (A.lab (j+1))]
    · simp [factor,A.next]
    · intro b _ hb
      exact if_neg (fun he => hb (A.order.pos.injective (he.symm.trans (A.next j))))
    · simp
  rw [← univ_product_univ,prod_product,← Equiv.prod_comp A.lab
    (fun i => ∏ b, A.factor (i,b)),← Equiv.prod_comp A.lab (fun _ => (-1:ℝ))]
  simp_rw [hrow,← prod_mul_distrib,neg_one_mul]

end Arrangement
end LabelData
end Polygon.Transfer
