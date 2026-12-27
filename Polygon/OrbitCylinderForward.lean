import Polygon.OrbitCylinderEveryTest

/-! # Forward lift of both twists and uniqueness of the resulting direction -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis

namespace Across
variable {n a b : ℕ} {c : Bool} {v r w l p : ℝ}

lemma negative {t B : ℝ} (h : Across t B v r w l)
    (hv : v ∈ Set.Ioc (-π) 0) (hx : 0 < dx w l) : w ∈ Set.Ioo (-π) 0 := by
  have he : sin w < 0 := by
    by_contra! hh
    exact hx.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.pos.le) hh)
  have hu : w < π := by
    have hh : w ≤ π := by linarith [h.speed.2,hv.2]
    exact hh.lt_of_ne (by rintro rfl;rw [sin_pi] at he;exact lt_irrefl _ he)
  exact lower ⟨by linarith [h.speed.1,hv.1],hu⟩ he

theorem forward (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hs : l^2 = X n c b ^ 2 + outerY n c a b ^ 2)
    (h₁ : Across (tilt n c) (-(Closing.scale n*b)) 0 (q n c) v r)
    (h₂ : Across 0 (Closing.scale n*a) v r w p) :
    w = shiftAngle n c a b ∧ p = l := by
  obtain ⟨hx,hy⟩ := shear_xy hn c b
  have hₓ : dx v r = X n c b := by
    rw [h₁.hor,hx,dx,dy,sin_zero,cos_zero]
    ring
  have hᵧ : dy v r = Y n c b := by
    rw [h₁.ver,hy,dx,dy,sin_zero,cos_zero]
    ring
  have hx' : dx w p = X n c b := by rw [h₂.hor,sin_zero,mul_zero,sub_zero,hₓ]
  have hy' : dy w p = outerY n c a b := by
    rw [h₂.ver,cos_zero,sin_zero,hₓ,hᵧ,outerY];ring
  have hp : p = l := by
    apply (sq_eq_sq₀ h₂.pos.le hl.le).mp
    rw [← norm_components w p,hx',hy',hs]
  have hv := h₁.negative ⟨by linarith [pi_pos],le_rfl⟩ (by rw [hₓ];exact x_pos hn hb c)
  have hw := h₂.negative ⟨hv.1,hv.2.le⟩ (by rw [hx'];exact x_pos hn hb c)
  have ht := shiftAngle_range hn ha hb c
  have hb' : π/n ≤ π := div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ n by omega))
  have hc := (signed_coords hn ha hb hl hs).2
  rw [dy,hp,hc] at hy'
  have he := mul_left_cancel₀ hl.ne' hy'
  have hh : -w = -shiftAngle n c a b := by
    rw [← arccos_cos (by linarith [hw.2] : 0 ≤ -w) (by linarith [hw.1]),
      ← arccos_cos (by linarith [ht.2] : 0 ≤ -shiftAngle n c a b) (by linarith [ht.1]),
      cos_neg,cos_neg,he]
  exact ⟨neg_injective hh,hp⟩

end Across

namespace CutTable
variable {n : ℕ} [NeZero n] {K : Body} (H : CutTable n K) {j : ℤ} {s : Bool} {v r : ℝ}
include H

theorem inclined_down (h : Projected n K (atWall n j s v) r) (a : ℕ) (i : ℤ) :
    ∃ w l, Across (i*(π/n)) (-(a*Twist.c n)) v r w l ∧
      Projected n K (atWall n j s w) l := by
  let k := if s then j+i else j-i
  let φ := i*(π/n)
  have he (t : ℝ) : atWall n k s t = atWall n j s (φ+t) := by
    cases s <;> simp [atWall,oriented,k,φ] <;> ring
  have hh : Projected n K (atWall n k s (v-φ)) r := by
    rw [he,add_sub_cancel]
    exact h
  obtain ⟨w,l,hw,hl⟩ := H.down hh a
  rw [he] at hl
  exact ⟨φ+w,l,by simpa only [add_sub_cancel] using hw.rotate φ,hl⟩

end CutTable
end Polygon.Transfer.Shear

