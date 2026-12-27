import Polygon.OrbitCylinderRecovery
import Polygon.OrbitShearAxes

/-! # Lifting the two inverse shears without angular wraparound -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Axis OrbitMark.Closing

/-- A shear step on a lifted angle. Between adjacent fixed rays the
domain and range stay in the same closed interval of width π. -/
structure Across (φ B v r w l : ℝ) : Prop where
  pos : 0 < l
  sector : ∃ d, v ∈ Set.Icc d (d+π) ∧ w ∈ Set.Icc d (d+π)
  hor : dx w l = dx v r - B * (cos φ * dx v r + sin φ * dy v r) * sin φ
  ver : dy w l = dy v r + B * (cos φ * dx v r + sin φ * dy v r) * cos φ

namespace Across
variable {n a b : ℕ} {c : Bool} {v r w l u p : ℝ}

lemma speed {φ B : ℝ} (h : Across φ B v r w l) :
    v - π ≤ w ∧ w ≤ v + π := by
  obtain ⟨d,⟨h₁,h₂⟩,h₃,h₄⟩ := h.sector
  constructor <;> linarith

lemma lower (hw : -2*π < w ∧ w < π) (hs : sin w < 0) :
    w ∈ Set.Ioo (-π) 0 := by
  constructor
  · by_contra! h
    have hh := sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.1] : 0 ≤ w+2*π)
      (by linarith)
    rw [sin_add_two_pi] at hh
    exact hs.not_ge hh
  · by_contra! h
    exact hs.not_ge (sin_nonneg_of_nonneg_of_le_pi h hw.2.le)

lemma origin (hw : -2*π < w ∧ w < π) (h : 0 < l)
    (hx : dx w l = 0) (hy : 0 < dy w l) : w = 0 := by
  have hs : sin w = 0 := (mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr h.ne')
  have hc : 0 < cos w := pos_of_mul_pos_right hy h.le
  have hc₁ : cos w = 1 := by
    have he := sin_sq_add_cos_sq w
    rw [hs] at he
    nlinarith
  exact (cos_eq_one_iff_of_lt_of_lt (by linarith [hw.1] : -(2*π) < w)
    (by linarith [hw.2,pi_pos])).mp hc₁

lemma inner_back (hn : 5 ≤ n) (hv : v ∈ Set.Ioo (-π) 0)
    (hx : dx v r = X n c b) (hy : dy v r = Y n c b)
    (h : Across (tilt n c) (scale n*b) v r w l) :
    w = 0 ∧ l = q n c := by
  obtain ⟨hx₀,hy₀⟩ := shear_xy hn c b
  have he := h.hor
  have hf := h.ver
  rw [hx,hy,hx₀,hy₀] at he hf
  have hx' : dx w l = 0 := he.trans (by ring)
  have hy' : dy w l = q n c := hf.trans (by ring)
  have hq : 0 < q n c := by
    have hc := (Twist.trig_pos hn).2.1
    unfold q
    split <;> positivity
  have hw := origin (w:=w)
    ⟨by linarith [hv.1,h.speed.1],by linarith [hv.2,h.speed.2]⟩ h.pos hx' (hy' ▸ hq)
  exact ⟨hw,by simpa [dy,hw] using hy'⟩

theorem undo (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : r^2 = X n c b ^ 2 + outerY n c a b ^ 2)
    (h₁ : Across 0 (-(scale n*a)) (shiftAngle n c a b) r v p)
    (h₂ : Across (tilt n c) (scale n*b) v p w l) :
    w = 0 ∧ l = q n c := by
  obtain ⟨hx,hy⟩ := signed_coords hn ha hb hr hs
  have he : dx v p = X n c b := by rw [h₁.hor,sin_zero,mul_zero,sub_zero]; exact hx.symm
  have hf : dy v p = Y n c b := by
    rw [h₁.ver,dx,dy,← hx,← hy,outerY,cos_zero,sin_zero]
    ring
  have ht := shiftAngle_range hn ha hb c
  have hl : π/n ≤ π := div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ n by omega))
  have hv : sin v < 0 := by
    have hp : 0 < dx v p := he.symm ▸ x_pos hn hb c
    by_contra! h
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₁.pos.le) h)
  have hd := lower (w := v) ⟨by linarith [ht.1,h₁.speed.1],
    by linarith [ht.2,h₁.speed.2]⟩ hv
  exact inner_back hn hd he hf h₂

end Across
end Polygon.Transfer.Shear
