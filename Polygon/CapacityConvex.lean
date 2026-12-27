import Mathlib

/-! A folded convex side profile is the integral of a nonnegative
decreasing function. The derivative at the midpoint can be assigned
the value zero, allowing a corner of the folded graph there. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set

abbrev edge : ℝ := 1/2
lemma edge_pos : 0 < edge := by norm_num [edge]

structure Profile (h : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ioc 0 edge) h
  cont : ContinuousOn h (Ioc 0 edge)
  nonneg : ∀ x ∈ Ioc 0 edge, 0 ≤ h x
  zero : h edge = 0

def weight (h : ℝ → ℝ) (x : ℝ) := if x < edge then -derivWithin h (Ioi x) x else 0

variable {h : ℝ → ℝ} (H : Profile h)

include H

lemma weight_pos {x : ℝ} (hx : x ∈ Ioc 0 edge) : 0 ≤ weight h x := by
  unfold weight
  split_ifs with ht
  · have hi : x ∈ interior (Ioc 0 edge) := by rw [interior_Ioc]; exact ⟨hx.1,ht⟩
    have hd := H.convex.rightDeriv_le_slope_of_mem_interior hi
      (show edge ∈ Ioc 0 edge from ⟨edge_pos,le_rfl⟩) ht
    refine neg_nonneg.mpr (hd.trans ?_)
    rw [slope_def_field,H.zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (H.nonneg _ hx)) (sub_nonneg.mpr ht.le)
  · exact le_rfl

lemma decreasing : AntitoneOn (weight h) (Ioc 0 edge) := by
  intro x hx y hy hxy
  by_cases ht : y < edge
  · rw [weight,weight,if_pos ht,if_pos (hxy.trans_lt ht)]
    apply neg_le_neg
    refine H.convex.monotoneOn_rightDeriv ?_ ?_ hxy
    · rw [interior_Ioc]; exact ⟨hx.1,hxy.trans_lt ht⟩
    · rw [interior_Ioc]; exact ⟨hy.1,ht⟩
  · rw [weight,if_neg ht]
    exact weight_pos H hx

theorem area {x : ℝ} (hx : x ∈ Ioc 0 edge) :
    IntervalIntegrable (weight h) volume x edge ∧
      (∫ y in x..edge, weight h y) = h x := by
  have hm : Icc x edge ⊆ Ioc (0:ℝ) edge :=
    fun _ h => ⟨hx.1.trans_le h.1,h.2⟩
  have hi : IntervalIntegrable (weight h) volume x edge :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hx.2]; exact (decreasing H).mono hm)
  refine ⟨hi,?_⟩
  have he : (∫ y in x..edge, weight h y) = (-h) edge - (-h) x := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.2
      (H.cont.neg.mono hm) ?_ hi
    intro y hy
    have hy' : y ∈ interior (Ioc 0 edge) := by
      rw [interior_Ioc]
      exact ⟨hx.1.trans hy.1,hy.2⟩
    rw [weight,if_pos hy.2]
    exact (H.convex.hasDerivWithinAt_rightDeriv_of_mem_interior hy').neg
  simpa only [Pi.neg_apply,H.zero,neg_zero,zero_sub,neg_neg] using he

end Polygon.Capacity.Side
