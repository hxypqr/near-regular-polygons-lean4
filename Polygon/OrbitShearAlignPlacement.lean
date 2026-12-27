import Polygon.OrbitEdgePlacement

/-! # A reference frame determines, and is determined by, its placement -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing DihedralGroup
variable {n : ℕ} [NeZero n]

lemma frame_unique (hn : 5 ≤ n) {g h : DihedralGroup n}
    (h₀ : perm g 0 = perm h 0) (h₁ : perm g 1 = perm h 1) : g = h := by
  have h₂ : (2 : ZMod n) ≠ 0 := by
    intro he
    have h' : ((2:ℕ) : ZMod n) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 n).mp h')
    omega
  have a := congrArg (ZMod.finEquiv n) h₀
  have b := congrArg (ZMod.finEquiv n) h₁
  cases g <;> cases h <;> simp [perm,posIdx] at a b ⊢
  · exact a
  · exact (h₂ (by linear_combination b - a)).elim
  · exact (h₂ (by linear_combination a - b)).elim
  · exact a

theorem placement_of_frame (hn : 5 ≤ n) (g : DihedralGroup n) {N : ℕ} (hN : n ∣ N) :
    ∃ P : Placement n, P.Align g ∧ ∀ h : DihedralGroup n, P.Align h → h = g := by
  have hz := (ZMod.natCast_eq_zero_iff N n).mpr hN
  let a := fun i : Fin n => (ZMod.finEquiv n) (perm g i)
  have start : a 1 - a 0 = 2*(N:ZMod n)+1 ∨ a 1 - a 0 = -(2*(N:ZMod n)+1) := by
    unfold a
    cases g
    · left; simp [perm,hz]
    · right; simp [perm,hz]
  have next : a (1+1) - a 1 = 2*(N:ZMod n)+1 ∨ a (1+1) - a 1 = -(2*(N:ZMod n)+1) := by
    unfold a
    cases g
    · left; simp [perm,hz]
    · right; simp [perm,hz]
  have chord : a 0 - a (1+1) = 2 ∨ a 0 - a (1+1) = -2 := by
    unfold a
    cases g
    · right; simp [perm]; ring
    · left; simp [perm]; ring
  let P : Placement n := ⟨N,hN,a 0,a 1,a (1+1),start,next,chord⟩
  have hp : P.Align g := by simp [Placement.Align,P,a,posIdx]
  exact ⟨P,hp,fun h hh => frame_unique hn (hh.1.trans hp.1.symm) (hh.2.1.trans hp.2.1.symm)⟩

end Polygon.Transfer.Shear.Order

