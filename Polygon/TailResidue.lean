import Polygon.TailLimit
import Polygon.TailAngle
import Polygon.TailNegative
import Polygon.TailDouble

/-! Exact residue on the sector boundary from real improper integrals. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

variable {a t : ℝ}

theorem jump_positive (ha : 0 < a) (ht : 0 < t) :
    jump a 1 t = -2*Complex.I * (π:ℂ) := by
  have he := (diff_limit lo_on ha).sub (diff_limit hi_on ha)
  rw [diff_integral ha] at he
  refine tendsto_nhds_unique tendsto_const_nhds (he.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← jump_const ha.ne' (mem_Ioi.mp hr) ht]
  have hz := jump_negative (neg_lt_zero.mpr ha) (mem_Ioi.mp hr)
  unfold jump at hz ⊢
  rw [sub_eq_zero.mp hz]
  ring

theorem jump_formula (ha : a ≠ 0) (ht : 0 < t) :
    jump a 2 t = if 0 < a then (t:ℂ) * (-2*Complex.I * (π:ℂ)) else 0 := by
  rw [jump_two ha ht]
  rcases lt_or_gt_of_ne ha with hn|hp
  · rw [if_neg hn.not_gt,jump_negative hn ht,mul_zero]
  · rw [if_pos hp,jump_positive hp ht]

end Polygon.Tail
