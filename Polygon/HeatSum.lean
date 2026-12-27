import Polygon.Regular
import Polygon.Variational

/-! Heat summability is a consequence of the first-order expansion.
A non-summable series has totalized sum zero. -/
noncomputable section
namespace Polygon
open Filter Topology Real

theorem ErosionInputs.summable {n : ℕ} {R : Body} (D : ErosionInputs n R)
    (K : Body) (t : ℝ) (ht : 0 < t) :
    Summable (fun j => exp (-t*eigen K j)) := by
  have hz : Tendsto (fun s : ℝ => s^2/2) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ => s^2/2) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨s, hpos, htime⟩ := (((D.leading K).eventually (lt_mem_nhds (area_pos K))).and
    (hz.eventually (gt_mem_nhds ht))).exists
  have h : Summable (fun j => exp (-(s^2/2)*eigen K j)) := by
    by_contra hns
    simp only [scaled,U,heat,tsum_eq_zero_of_not_summable hns,mul_zero,lt_self_iff_false] at hpos
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ h
  intro j
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg htime.le) (eigen_nonneg K j)
end Polygon
