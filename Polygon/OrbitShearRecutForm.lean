import Polygon.OrbitShearRecutVertical
import Polygon.OrbitShearRecutContraction

/-! A developed leg in a framing of either tiling. The framing is
chosen afresh after a twist. No equality of reflection words is used
or required. Vertical rays are eliminated using the first flight. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Billiard
variable {n : ℕ} [NeZero n] {K : Body} {L : Leg n} {x y : ℝ}

/-- All frames obtained by shifts of the side direction by an integral
multiple of π/n, with either horizontal orientation. -/
def Framed (L : Leg n) (x y : ℝ) : Prop :=
  ∃ (j : ℤ) (t : ℝ), (t = bearing L - j*(π/n) ∨ t = -(bearing L - j*(π/n))) ∧
    x = dx t (L.length 0) ∧ y = dy t (L.length 0)

lemma Framed.metric (h : Framed L x y) : x^2 + y^2 = (L.length 0)^2 := by
  obtain ⟨j,t,_,rfl,rfl⟩ := h
  exact norm_components _ _

lemma Framed.equiv (h : Framed L x y) (hn : 5 ≤ n) :
    (canonical hn).available (Piece.single L) ↔ (canonical hn).has x y := by
  obtain ⟨j,t,ht,rfl,rfl⟩ := h
  rw [Atlas.single]
  change _ ↔ (canonical hn).along t _
  have hr : (canonical hn).Reflects := canonical_reflects hn
  have he : (canonical hn).along (bearing L) (L.length 0) ↔
      (canonical hn).along (bearing L-j*(π/n)) (L.length 0) := by
    constructor
    · intro ha
      simpa only [Int.cast_neg,neg_mul,sub_eq_add_neg] using ha.shift_int hr (-j)
    · intro ha
      simpa only [sub_add_cancel] using ha.shift_int hr j
  rcases ht with rfl|rfl
  · exact he
  · exact he.trans ⟨fun h => h.neg hr,fun h => by simpa only [neg_neg] using h.neg hr⟩

theorem reflecting_frame (hn : 5 ≤ n) (hK : Regular n K) (h : Trajectory K L 0)
    (hw : L.word ≠ []) :
    ∃ (x y : ℝ) (k : ℕ), Framed L x y ∧ 0 < x ∧ 0 < k ∧
      |y - k * (Twist.c n*x)| ≤ Twist.c n*x/2 ∧
      2 * (x^2 + (y - k*(Twist.c n*x))^2) ≤ (L.length 0)^2 := by
  obtain ⟨j,hj⟩ := nearest_axis hn (bearing L)
  let s := |bearing L - j*(π/n)|
  have hs : 0 < s := abs_pos.mpr (sub_ne_zero.mpr (fun he => hw (axial_direct hn hK h he)))
  have ht : s ≤ π/n/2 := hj
  have hp : π/n < π/2 := (Twist.angle_range hn).2
  have hl : 0 < L.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr L.nonzero)
  let x := L.length 0 * sin s
  let y := L.length 0 * cos s
  have hf : Framed L x y := by
    refine ⟨j,-s,?_,by simp [dx,x],by simp [dy,y]⟩
    rcases le_total (bearing L-j*(π/n)) 0 with h|h
    · exact .inl (by rw [show s = _ from abs_of_nonpos h,neg_neg])
    · exact .inr (congrArg Neg.neg (abs_of_nonneg h))
  have hx : 0 < x := mul_pos hl (sin_pos_of_pos_of_lt_pi hs (by linarith [pi_pos]))
  have hy : 0 < y := mul_pos hl (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
  obtain ⟨k,hk⟩ := nearest_twist (mul_pos (Twist.trig_pos hn).2.2.2 hx) hy.le
  have hn' := half_length hn hs ht (L := L.length 0) hk
  refine ⟨x,y,k,hf,hx,?_,hk,hn'⟩
  by_contra! h₀
  rw [Nat.eq_zero_of_le_zero h₀,Nat.cast_zero,zero_mul,sub_zero] at hn'
  change 2*(x^2+y^2) ≤ (L.length 0)^2 at hn'
  nlinarith [hf.metric]

end Polygon.Transfer.Shear.Axis

