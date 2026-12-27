import Polygon.OrbitHexCyclotomic

/-! # Algebraic evaluation of the two weights

The same expressions over the coefficient ring specialize to the
real trace weights and to the finite-field computation. -/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete

open Real

local instance : Fact (Nat.Prime 10009) := ⟨modulus_prime⟩

def inverse (i : Idx) : Coeff := ((root_unit i).unit⁻¹ : Coeffˣ)

lemma inverse_eq (i : Idx) : inverse i * radical i = 1 := (root_unit i).unit.inv_val

lemma map_inverse {K : Type} [Field K] (φ : Coeff →+* K) (i : Idx) :
    φ (inverse i) = (φ (radical i))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul,inverse_eq,map_one])

def half : Coeff := inverse none ^ 2

lemma map_half {K : Type} [Field K] (φ : Coeff →+* K) : φ half = (2:K)⁻¹ := by
  have hs : radical none ^ 2 = 2 := by
    apply inj
    rw [map_pow,map_ofNat,(radical_values none).1,← Complex.ofReal_pow]
    norm_num [prime,Real.sq_sqrt]
  rw [half,map_pow,map_inverse,inv_pow,← map_pow,hs,map_ofNat]

def axis (i : Fin 14) : Idx := some (some i)
def index (i : Fin 12) : Fin 14 := ⟨i.val+2,by omega⟩

def xLift (i : Fin 14) : Coeff :=
  let c := (1+18*(parameters i:Coeff)) * inverse (axis i)
  (1-4*c^3+3*c)*half

def yLift (i : Fin 14) : Coeff :=
  let s := -18 * radical (some none) * (parameters i:Coeff) * inverse (axis i)
  (1+3*s-4*s^3)*half

def lift₁ (i : Fin 12) : Coeff :=
  (xLift 0 - yLift (index i)) * (xLift 1 - (1-yLift (index i)))

def lift₂ (i : Fin 12) : Coeff :=
  (xLift 0 - (1-yLift (index i))) * (xLift 1 - yLift (index i))

lemma x_embed (i : Fin 14) : embed (xLift i) = X (parameters i) := by
  simp [xLift,X,C,div_eq_mul_inv,map_ofNat,map_half,map_inverse,show ∀ t, embed (radical t) = (↑(√(prime t)) : ℂ) from fun t => (radical_values t).1,axis,prime]

lemma y_embed (i : Fin 14) : embed (yLift i) = Y (parameters i) := by
  simp [yLift,Y,S,div_eq_mul_inv,map_ofNat,map_half,map_inverse,show ∀ t, embed (radical t) = (↑(√(prime t)) : ℂ) from fun t => (radical_values t).1,axis,prime]

lemma y_trial (i : Fin 12) : embed (yLift (index i)) = Y (trials i) := by
  rw [y_embed, index,trial_parameters]

theorem weight₁ (i : Fin 12) : embed (lift₁ i) = w₁ (trials i) := by
  simp only [lift₁,map_mul,map_sub,map_one,x_embed,y_trial,w₁,weight,
    show parameters 0 = 17 by decide,show parameters 1 = 24 by decide,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

theorem weight₂ (i : Fin 12) : embed (lift₂ i) = w₂ (trials i) := by
  simp only [lift₂,map_mul,map_sub,map_one,x_embed,y_trial,w₂,weight,
    show parameters 0 = 17 by decide,show parameters 1 = 24 by decide,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

def xMod (i : Fin 14) : ZMod 10009 :=
  let c := (1+18*(parameters i:ZMod 10009)) / rootsMod i
  (1-4*c^3+3*c)/2

def yMod (i : Fin 14) : ZMod 10009 :=
  let s := -18 * 6243 * (parameters i:ZMod 10009) / rootsMod i
  (1+3*s-4*s^3)/2

lemma x_reduce (i : Fin 14) : reduce (xLift i) = xMod i := by
  simp [xLift,xMod,div_eq_mul_inv,map_ofNat,map_half,map_inverse,show ∀ t, reduce (radical t) = residue t from fun t => (radical_values t).2,axis,residue]

lemma y_reduce (i : Fin 14) : reduce (yLift i) = yMod i := by
  simp [yLift,yMod,div_eq_mul_inv,map_ofNat,map_half,map_inverse,show ∀ t, reduce (radical t) = residue t from fun t => (radical_values t).2,axis,residue]

theorem reduce₁ (i : Fin 12) : reduce (lift₁ i) =
    (xMod 0 - yMod (index i)) * (xMod 1 - (1-yMod (index i))) := by
  simp only [lift₁,map_mul,map_sub,map_one,x_reduce,y_reduce]

theorem reduce₂ (i : Fin 12) : reduce (lift₂ i) =
    (xMod 0 - (1-yMod (index i))) * (xMod 1 - yMod (index i)) := by
  simp only [lift₂,map_mul,map_sub,map_one,x_reduce,y_reduce]

end Hexagon.Concrete
end Polygon
