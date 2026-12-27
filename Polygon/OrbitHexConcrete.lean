import Polygon.OrbitHexOrder
import Polygon.OrbitHexSpecial
import Polygon.OrbitHexConstants

/-! # Simultaneous specialization of the hexagon coefficients

The first evaluation is injective. The second has the prescribed
values on i, √2, √3 and every independent prime radical. Denominators
invertible modulo 10009 may be cleared inside the graph. -/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete

open Real

def realOrder := Radical.order prime residue squares
def both := Special.complexOrder realOrder 3303 imaginary

abbrev Coeff := ↥(Special.clear both)
def embed : Coeff →+* ℂ := Special.first both
def reduce : Coeff →+* ZMod 10009 := Special.second both

theorem inj : Function.Injective embed := by
  apply Special.injective
  exact Special.complex_zero realOrder 3303 imaginary
    (fun _ hx hz => Radical.lattice_zero prime residue primes distinct hx hz)

theorem enter {z : ℂ × ZMod 10009} (h : z ∈ both) : z ∈ Special.clear both :=
  ⟨1,by simp,by simpa using h⟩

theorem root_pair (i : Idx) : ((↑(√(prime i)) : ℂ),residue i) ∈ both := by
  exact ⟨_,Radical.generator_mem prime residue squares i,0,realOrder.zero_mem,
    by simp [Radical.generator,Special.pack]⟩

def radical (i : Idx) : Coeff := ⟨_,enter (root_pair i)⟩

theorem radical_values (i : Idx) :
    embed (radical i) = (↑(√(prime i)) : ℂ) ∧ reduce (radical i) = residue i := ⟨rfl,rfl⟩

theorem i_pair : (Complex.I,(3303:ZMod 10009)) ∈ both :=
  ⟨0,realOrder.zero_mem,1,realOrder.one_mem,by simp [Special.pack]⟩

def imagUnit : Coeff := ⟨_,enter i_pair⟩

theorem i_values : embed imagUnit = Complex.I ∧ reduce imagUnit = 3303 := ⟨rfl,rfl⟩

local instance : Fact (Nat.Prime 10009) := ⟨modulus_prime⟩

/-- Every radical in the list is a unit of the localized coefficient ring. -/
theorem root_unit (i : Idx) : IsUnit (radical i) := by
  have hne : (prime i : ZMod 10009) ≠ 0 := by
    rw [← squares]
    exact pow_ne_zero _ (residue_ne i)
  have hunit : IsUnit (prime i : Coeff) := by
    have hu := isUnit_iff_ne_zero.mpr hne
    have hp : (prime i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (primes i).ne_zero
    let z : ℂ × ZMod 10009 := (((prime i : ℂ))⁻¹,((prime i : ZMod 10009))⁻¹)
    have hz : (prime i : ℂ × ZMod 10009) * z = 1 := by
      apply Prod.ext <;> simp [z,hp,hne]
    have hm : z ∈ Special.clear both := ⟨prime i,hu,by rw [hz];exact both.one_mem⟩
    refine isUnit_iff_exists_inv.mpr ⟨(⟨z,hm⟩ : Coeff),?_⟩
    apply inj
    simp only [map_mul,map_natCast,map_one]
    exact mul_inv_cancel₀ hp
  have hs : (radical i)^2 = (prime i : Coeff) := by
    apply inj
    rw [map_pow,map_natCast,(radical_values i).1,← Complex.ofReal_pow,Real.sq_sqrt
      (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [← hs] at hunit
  exact (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hunit

end Hexagon.Concrete
end Polygon
