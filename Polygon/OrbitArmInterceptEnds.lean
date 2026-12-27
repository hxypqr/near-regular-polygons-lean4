import Polygon.OrbitArmInterceptRow

/-! # Initial physical edges and final virtual edges

The next edge after the last impact has a known midpoint. Its upper
vertex recovers the terminal label without a further collision. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
variable {n : ℕ} [NeZero n] {X l T : ℝ} {p : List (Fin n)} {b e : Plane}

lemma mid_one :
    mid (1:Fin n) = vertex n 0 + OrbitMark.side (0:Fin n) +
      (1/2:ℝ) • OrbitMark.side (1:Fin n) := by
  simp only [mid,normal,OrbitMark.side,zero_add]
  module

lemma axis_side : axis false (0:Fin n) = OrbitMark.side (0:Fin n) := by
  simp [axis,initial,turn,rot_apply]

lemma side_begin (hn : 5 ≤ n) (l : ℝ) (hX : 0 < X) :
    Track (vertex n 0) (axis false (0:Fin n)) 1 l X ([] : List (Fin n)) 1 2 1 (1/2) 0 := by
  have ha : OrbitMark.side (1:Fin n) = turn (2*Twist.angle n) (axis false (0:Fin n)) := by
    simpa [axis_side] using side_next hn 0
  refine ⟨⟨by simp [parity],?_,?_⟩,axis_unit hn _ _,.inl rfl,hX,by
    simp [Billiard.Intercepts]⟩
  · change OrbitMark.side (1:Fin n) = _
    simpa using ha
  · change mid (1:Fin n) = _
    have hm := (margins hn).2.2.2.2.1
    have hc : C n*w n 2 = 1+cos (2*Twist.angle n) := by
      norm_num [margin,co] at hm
      linarith
    rw [mid_one,← axis_side,ha,loc,hc,w_two,turn,rot_apply]
    module

lemma chord_begin (hn : 5 ≤ n) (l : ℝ) (hX : 0 < X) :
    Track (vertex n 0) (axis true (0:Fin n)) (-1) l X ([] : List (Fin n)) 1 1 1 (co n 1) 0 := by
  have ha : OrbitMark.side (1:Fin n) = turn (Twist.angle n) (axis true (0:Fin n)) := by
    rw [axis,initial,if_pos rfl,turn_comp,← two_mul]
    simpa using side_next hn 0
  have hb : OrbitMark.side (0:Fin n) = turn (-Twist.angle n) (axis true (0:Fin n)) := by
    rw [axis,initial,if_pos rfl,turn_comp,neg_add_cancel]
    simp [turn,rot_apply]
  refine ⟨⟨by simp [parity],?_,?_⟩,axis_unit hn _ _,.inr rfl,hX,by
    simp [Billiard.Intercepts]⟩
  · change OrbitMark.side (1:Fin n) = _
    simpa using ha
  · change mid (1:Fin n) = _
    rw [mid_one,hb,ha,loc,cot_first hn,co_one,w_one]
    simp only [turn,rot_apply,cos_neg,sin_neg]
    module

lemma side_end (hn : 5 ≤ n)
    (a : Track b e 1 l X p 0 0 (-1) T X) (ht : T+1/2 = l*X) :
    develop p (vertex n 1) = b+ray e 1 l X := by
  have hh := (a.ends hn).2
  simp only [zero_add,w,co,Nat.cast_zero,zero_mul,cos_zero,sin_zero] at hh
  rw [hh,show T = l*X - 1/2 by linarith]
  unfold loc ray
  module

lemma chord_end (hn : 5 ≤ n)
    (a : Track b e (-1) l X p 1 1 1 T X) (ht : T + co n 1 = l*X) :
    develop p (vertex n (1+1)) = b+ray e (-1) l X := by
  have hh := (a.ends hn).2
  rw [hh,cot_first hn,show T = l*X - co n 1 by linarith]
  unfold loc ray
  module

end Polygon.Transfer.Shear.Core.Arms
