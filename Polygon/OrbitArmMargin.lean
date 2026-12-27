import Polygon.OrbitShearCoreLoop

/-! # First and last inequalities along a row of developed sides -/
namespace Polygon.Transfer.Shear.Core.Arms

/-- The two signed offsets of the first and last relevant vertices.
The ray passes between them exactly when both endpoint tests hold. -/
def Pass (p q lower upper : ℝ) : Prop :=
  0 < p + lower ∧ q - upper < 0

theorem row_test {r : ℕ} {L w D δ : ℝ} {u : ℕ → ℝ}
    (hu : ∀ i ≤ r, |u i| ≤ w) (hw : w ≤ L)
    (h : Pass D (D + ((r:ℝ)+1)*L - δ) ((L-u 0)/2) ((L-u r)/2)) :
    ∀ i ≤ r, 0 < D + (i:ℝ)*L + (L-u i)/2 ∧
      D + (i:ℝ)*L + (L+u i)/2 - δ < 0 := by
  intro i hi
  have hw' := abs_nonneg (u 0)
  have h₀ := abs_le.mp (hu 0 (Nat.zero_le _))
  have h₁ := abs_le.mp (hu i hi)
  have h₂ := abs_le.mp (hu r le_rfl)
  have hL : 0 ≤ L := hw'.trans ((hu 0 (Nat.zero_le _)).trans hw)
  rcases h with ⟨hp,hq⟩
  constructor
  · by_cases h : i = 0
    · subst i
      simpa using hp
    have h' : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith [mul_le_mul_of_nonneg_right h' hL]
  · by_cases h : i = r
    · subst i
      linarith
    have h' : (i:ℝ)+1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hi h)
    linarith [mul_le_mul_of_nonneg_right h' hL]

/-- The single parallel wall in a degenerate row is also covered by Pass. -/
theorem side_test {t v : ℝ} (ht : t < 1) (hv : 0 < v) :
    Pass (1/2-t) (1/2-v) (1/2) (1/2) := by
  constructor <;> linarith

theorem large_test {c g w x y z t u : ℝ}
    (hc : g < 2*c) (hw : g ≤ 2*w)
    (h₀ : x < g) (h₁ : 0 < y) (h₁' : y < g)
    (h₂ : 0 < z) (h₂' : z < g) (h₃ : 0 < t) (h₃' : t < g) (h₄ : 0 < u) :
    Pass (c-x) (g-c-y) c c ∧
    Pass (g-c-y) (w-z) c w ∧
    Pass (w-z) (g-w-t) w w ∧
    Pass (g-w-t) (c-u) w c := by
  unfold Pass
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem small_test {c g x y z : ℝ}
    (h₀ : x < 2*c) (h₁ : g < y) (h₁' : y < 2*c) (hg : 0 < g) (h₂ : 0 < z) :
    Pass (c-x) (c+g-y) c c ∧ Pass (c+g-y) (c-z) c c := by
  unfold Pass
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

end Polygon.Transfer.Shear.Core.Arms
