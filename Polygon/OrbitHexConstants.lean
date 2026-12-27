import Polygon.OrbitHexArithmetic

/-! # The concrete primes and their matching residues -/
namespace Polygon
namespace Hexagon.Concrete

abbrev Idx := Option (Option (Fin 14))

def prime : Idx → ℕ
  | none => 2
  | some none => 3
  | some (some i) => radicand (parameters i)

def residue : Idx → ZMod 10009
  | none => 5590
  | some none => 6243
  | some (some i) => rootsMod i

theorem primes : ∀ i, Nat.Prime (prime i)
  | none => Nat.prime_two
  | some none => Nat.prime_three
  | some (some i) => prime_samples i

theorem distinct : Function.Injective prime := by
  have h : ∀ i j, prime i = prime j → i = j := by decide +kernel
  exact fun _ _ => h _ _

theorem squares : ∀ i, residue i ^ 2 = (prime i : ZMod 10009)
  | none => by decide
  | some none => by decide
  | some (some i) => (specialized i).1

theorem residue_ne : ∀ i, residue i ≠ 0
  | none => by decide
  | some none => by decide
  | some (some i) => root_ne i

theorem imaginary : (3303 : ZMod 10009)^2 = -1 := by decide

theorem cyclotomic :
    (5590:ZMod 10009) * 6243 + 5590 + 3303 * (5590 * 6243 - 5590) = 4 * 3107 := by decide

end Hexagon.Concrete
end Polygon
