import Polygon.OrbitEdge

/-! # Closure of the two long side strings and the span-two chord

The net step of each string is ±1 because its half-length is divisible
by n. For n at least five closure forces the two steps to agree, and
the three endpoints are a dihedral copy of the canonical endpoints.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open DihedralGroup

variable {n : ℕ} [NeZero n]

structure Placement (n : ℕ) [NeZero n] where
  N : ℕ
  divisible : n ∣ N
  a : ZMod n
  b : ZMod n
  c : ZMod n
  first : b-a = 2*(N:ZMod n)+1 ∨ b-a = -(2*(N:ZMod n)+1)
  second : c-b = 2*(N:ZMod n)+1 ∨ c-b = -(2*(N:ZMod n)+1)
  chord : a-c = 2 ∨ a-c = -2

namespace Placement
variable (P : Placement n)

def Align (g : DihedralGroup n) : Prop :=
  perm g 0 = posIdx P.a ∧ perm g 1 = posIdx P.b ∧ perm g (1+1) = posIdx P.c

theorem orientation (hn : 5 ≤ n) :
    (P.b = P.a + 1 ∧ P.c = P.a + 1 + 1) ∨
    (P.b = P.a - 1 ∧ P.c = P.a - 1 - 1) := by
  have hn' : (2:ZMod n) ≠ 0 := by
    have ht : ((2:ℕ):ZMod n) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 n).mp h)
      omega
    simpa using ht
  have h₀ : P.c ≠ P.a := by
    intro h
    have hh := P.chord
    rw [h,sub_self] at hh
    exact hh.elim (Ne.symm hn') (Ne.symm (neg_ne_zero.mpr hn'))
  have hN := (ZMod.natCast_eq_zero_iff P.N n).mpr P.divisible
  have h₁ := P.first
  have h₂ := P.second
  simp only [hN,mul_zero,zero_add,sub_eq_iff_eq_add] at h₁ h₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · left;rw [h₂,h₁];constructor <;> abel
  · exfalso;apply h₀;rw [h₂,h₁];abel
  · exfalso;apply h₀;rw [h₂,h₁];abel
  · right;rw [h₂,h₁];constructor <;> abel

theorem aligned (hn : 5 ≤ n) : ∃ g, P.Align g := by
  rcases P.orientation hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine ⟨r P.a,?_⟩
    change posIdx P.a + 0 = _ ∧ posIdx P.a + 1 = _ ∧ posIdx P.a + (1+1) = _
    simp [h₁,h₂,posIdx,add_assoc]
  · refine ⟨sr (-P.a),?_⟩
    change -(posIdx (-P.a)+0) = _ ∧ -(posIdx (-P.a)+1) = _ ∧
      -(posIdx (-P.a)+(1+1)) = _
    simp only [h₁,h₂,posIdx,map_neg,map_sub,map_one]
    constructor
    · abel
    · constructor <;> abel

end Placement
end Closing
end OrbitMark
end Polygon
