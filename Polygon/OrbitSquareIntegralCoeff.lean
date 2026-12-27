import Polygon.OrbitSquareIntegralValues
import Polygon.SquareModes

/-! Closed form for the first variation. The separate diagonal case
is needed when the first frequency of the testing mode is unchanged. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
variable {m n i j : ℕ}

lemma gap_expr (m i : ℕ) : gap m i = ((i:ℝ)^2 - m^2) * π^2 := by
  unfold gap freq
  ring

lemma diff_ne (h : i ≠ m) : (i:ℝ)^2 - m^2 ≠ 0 := by
  intro he
  apply gap_ne h
  rw [gap_expr, he, zero_mul]

lemma sc_explicit (h : i%2 ≠ m%2) :
    sc m i = 2 * m * i / ((i:ℝ)^2 - m^2) := by
  have he := diff_ne (show i ≠ m by omega)
  rw [sc_diff h, gap_expr]
  unfold freq
  field_simp

lemma xsc_explicit (h : i%2 = m%2) (he : i ≠ m) :
    xsc m i = -((m:ℝ)*i) / ((i:ℝ)^2-m^2) := by
  have hg := diff_ne he
  rw [xsc_same h he, gap_expr]
  unfold freq
  field_simp

lemma xss_explicit (h : i%2 ≠ m%2) :
    xss m i = -4 * m * i / (((i:ℝ)^2-m^2)^2*π^2) := by
  have he := diff_ne (show i ≠ m by omega)
  rw [xss_diff h, gap_expr]
  unfold freq
  field_simp

lemma first_formula (hm : 0 < m) (hn : 0 < n) (i j : ℕ) :
    16 * (-(freq m)^2 * (if m=i then (1:ℝ)/2 else 0) * xss n j +
      xsc m i * sc n j) = firstVariation m n i j := by
  unfold firstVariation
  by_cases hi : i%2 = m%2
  · by_cases hj : j%2 = n%2
    · rw [xss_same hn hj, sc_same hj]
      simp [hj]
    have hz : ¬ (i%2 ≠ m%2 ∨ j%2 = n%2) := by simp [hi, hj]
    rw [if_neg hz, sc_explicit hj]
    dsimp only
    have hb := diff_ne (show j ≠ n by omega)
    by_cases he : i=m
    · subst i
      rw [if_pos rfl, sub_self, if_pos rfl, xsc_diag hm, xss_explicit hj]
      unfold freq
      field_simp
      ring
    have ha := diff_ne he
    rw [if_neg (Ne.symm he), if_neg ha, xsc_explicit hi he]
    field_simp
    ring
  have he : m ≠ i := by omega
  rw [if_neg he, xsc_diff hi]
  simp [hi]

end Polygon.Square.Sine
