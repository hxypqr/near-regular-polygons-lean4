import Polygon.OrbitHexConcrete
import Polygon.OrbitHexHoneycomb

/-! # The explicit reduction at the twenty-fourth root of unity

The certificate now uses one concrete coefficient ring. Its two
ring maps, the injectivity of the complex embedding and the images
of the radicals and root of unity are all theorems. -/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete
open Real Module OrbitMark OrbitFactor Transfer

local instance : Fact (Nat.Prime 10009) := ⟨modulus_prime⟩

def O := Complex.exp (((π/12:ℝ):ℂ) * Complex.I)

theorem O_formula :
    4 * O = (↑(√2) * ↑(√3) + ↑(√2) + Complex.I * (↑(√2) * ↑(√3) - ↑(√2)) : ℂ) := by
  rw [O,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    show (π/12:ℝ) = π/4 - π/6 by ring,Real.cos_sub,Real.sin_sub,
    cos_pi_div_four,sin_pi_div_four,cos_pi_div_six,sin_pi_div_six]
  push_cast
  ring

theorem O_pair : (O,(3107:ZMod 10009)) ∈ Special.clear both := by
  let a := Radical.generator prime residue none
  let b := Radical.generator prime residue (some none)
  have ha : a ∈ realOrder := Radical.generator_mem _ _ squares _
  have hb : b ∈ realOrder := Radical.generator_mem _ _ squares _
  refine ⟨4,isUnit_iff_ne_zero.mpr (by decide),_,realOrder.add_mem (realOrder.mul_mem ha hb) ha,
    _,realOrder.sub_mem (realOrder.mul_mem ha hb) ha,?_⟩
  apply Prod.ext
  · simpa [Special.pack,a,b,Radical.generator,prime] using O_formula
  · simpa [Special.pack,a,b,Radical.generator,residue] using cyclotomic.symm

def unity : Coeff := ⟨_,O_pair⟩
theorem unity_values : embed unity = O ∧ reduce unity = 3107 := ⟨rfl,rfl⟩

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Invariants n ι}

theorem certificate (ht : n = 6)
    (mat : ∀ i : Fin 6, Matrix (Fin (width i)) (Fin (width i)) Coeff)
    (hm : ∀ i, (mat i).map reduce = matrix (width i) (block i))
    (frame : Frame A.presentationMap) (pairs : Fin 12 → Pair n)
    (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hb : ∀ i j, (pairs (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hh : ∀ i, (pairs i).Honeycomb (trials i))
    (hr : ∀ i j, frame.reRow i ((mat i).map embed j) =
      (pairs (sample i j)).normalizedRow A (trials (sample i j)) (i.val+1))
    (hi : ∀ i j, frame.imRow i ((mat i).map embed j) = 0) :
    HexRows hn hR A :=
  of_honeycomb ht reduce embed inj mat hm frame pairs cut hb hh hr hi

end Hexagon.Concrete
end Polygon
