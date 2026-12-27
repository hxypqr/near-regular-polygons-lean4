import Polygon.SpectralGrowth
import Polygon.Index

/-! # Recovering ordered eigenvalues from integer heat times

After removing the first j summands, the next eigenvalue is squeezed
between the leading contribution and the tail at time one times an
exponential. Taking a sufficiently large integer time separates any
fixed upper or lower threshold. Multiplicities require no special case. -/

noncomputable section
namespace Polygon.HeatSample
open Filter Topology Real Finset

private def remainder (P : Body) (j m : ℕ) :=
  heat P (m+1) - ∑ k ∈ range j, exp (-(m+1:ℝ)*eigen P k)

private theorem remainder_eq (P : Body) (j m : ℕ) :
    remainder P j m = ∑' k, exp (-(m+1:ℝ)*eigen P (k+j)) := by
  have h := heat_summable P (show 0 < (m:ℝ)+1 by positivity)
  rw [remainder,heat,← h.sum_add_tsum_nat_add j,add_sub_cancel_left]

private theorem lower_remainder (P : Body) (j m : ℕ) :
    exp (-(m+1:ℝ)*eigen P j) ≤ remainder P j m := by
  rw [remainder_eq]
  have h := (summable_nat_add_iff j).mpr
    (heat_summable P (show 0 < (m:ℝ)+1 by positivity))
  simpa only [zero_add] using h.le_tsum 0 (fun _ _ => (exp_pos _).le)

private theorem upper_remainder (P : Body) (j m : ℕ) :
    remainder P j m ≤ exp (-(m:ℝ)*eigen P j) * heat P 1 := by
  rw [remainder_eq,heat,← tsum_mul_left]
  have h := (summable_nat_add_iff j).mpr
    (heat_summable P (show 0 < (m:ℝ)+1 by positivity))
  apply h.tsum_le_tsum _ ((heat_summable P zero_lt_one).mul_left _)
  intro k
  rw [← exp_add,exp_le_exp]
  linarith only [eigen_ordered P (Nat.le_add_right k j),
    mul_le_mul_of_nonneg_left (eigen_ordered P (Nat.le_add_left j k)) (Nat.cast_nonneg (α:=ℝ) m)]

private theorem threshold {a b : ℝ} (h : a < b) (C : ℝ) :
    ∃ m : ℕ, exp (-(m:ℝ)*b) * C < exp (-(m+1:ℝ)*a) := by
  have he : Tendsto (fun m : ℕ => exp (-(b-a) * m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h)))
  have ht := he.mul_const C
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (exp_pos (-a)))).exists
  refine ⟨m,?_⟩
  have hs := mul_lt_mul_of_pos_left hm (exp_pos (-(m:ℝ)*a))
  rw [← mul_assoc,← exp_add,← exp_add] at hs
  convert hs using 2 <;> congr 1 <;> ring

theorem from_moments {K : ℕ → Body} {R : Body}
    (h : ∀ m : ℕ, Tendsto (fun i => heat (K i) ((m:ℝ)+1)) atTop (𝓝 (heat R ((m:ℝ)+1))))
    (j : ℕ) : Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have ht (m : ℕ) : Tendsto (fun i => remainder (K i) j m) atTop (𝓝 (remainder R j m)) := by
      apply (h m).sub
      exact tendsto_finsetSum (range j) fun k hk =>
        ((ih k (mem_range.mp hk)).const_mul (-(m+1:ℝ))).rexp
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      obtain ⟨m,hm⟩ := threshold ha (heat R 1)
      filter_upwards [(ht m).eventually (gt_mem_nhds ((upper_remainder R j m).trans_lt hm))]
        with i hi
      by_contra! hx
      exact hi.not_ge ((exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (by positivity)))).trans
        (lower_remainder (K i) j m))
    · intro b hb
      obtain ⟨m,hm⟩ := threshold hb (heat R 1+1)
      have h₁ : Tendsto (fun i => heat (K i) 1) atTop (𝓝 (heat R 1)) := by simpa using h 0
      filter_upwards [(ht m).eventually (lt_mem_nhds (hm.trans_le (lower_remainder R j m))),
        h₁.eventually (gt_mem_nhds (lt_add_one _))] with i hi hc
      by_contra! hx
      refine hi.not_ge ((upper_remainder (K i) j m).trans ?_)
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by simp)))
        hc.le (tsum_nonneg fun _ => (exp_pos _).le) (exp_pos _).le

end Polygon.HeatSample
