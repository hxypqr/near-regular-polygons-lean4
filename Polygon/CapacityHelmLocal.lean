import Polygon.CapacityHelmDerivative
import Polygon.CapacityHelmLimit

/-! Interior Lipschitz control by variation of two local averages down
to zero radius. This estimate applies at every pair of Lebesgue points. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped NNReal

variable {f : Plane → ℝ} {U : Set Plane} {x y : Plane} {Λ B R : ℝ}

lemma local_bound (hf : Integrable f volume) (he : Equation U f Λ)
    (hr : 0 < R) (hB : 0 ≤ B)
    (hU : closedBall x R ∪ closedBall y R ⊆ U)
    (hb : ∀ᵐ p ∂volume, p ∈ closedBall x R ∪ closedBall y R → ‖f p‖ ≤ B)
    {C D : ℝ≥0} (hC : LipschitzWith C φ) (hD : LipschitzWith D ψ)
    (hx : Tendsto (avg f x) (𝓝[>] (0:ℝ)) (𝓝 (mass*f x)))
    (hy : Tendsto (avg f y) (𝓝[>] (0:ℝ)) (𝓝 (mass*f y))) :
    mass * dist (f x) (f y) ≤
      2*size 1*B*C*dist x y/R + |Λ| *size 1*B*D*dist x y*R := by
  let A t := avg f x t - avg f y t
  let A' t := (-Λ/(2*t))*raw f ψ x t - (-Λ/(2*t))*raw f ψ y t
  have ht (r) (hr' : r ∈ Ioc (0:ℝ) R) : HasDerivWithinAt A (A' r) (Ioc 0 R) r :=
    ((mean_deriv hf he hr'.1 (fun _ h => hU (.inl (closedBall_subset_closedBall hr'.2 h)))).sub
      (mean_deriv hf he hr'.1 (fun _ h => hU (.inr (closedBall_subset_closedBall hr'.2 h))))).hasDerivWithinAt
  have hd (r) (hr' : r ∈ Ioc (0:ℝ) R) : ‖A' r‖ ≤ |Λ| *size 1*B*D*dist x y := by
    have hp := hr'.1
    have hbr : ∀ᵐ p ∂volume, p ∈ closedBall x r ∪ closedBall y r → ‖f p‖ ≤ B :=
      hb.mono fun _ hp h => hp (union_subset_union (closedBall_subset_closedBall hr'.2)
        (closedBall_subset_closedBall hr'.2) h)
    unfold A'
    rw [← mul_sub,norm_mul,norm_div,norm_neg,Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*r)]
    refine (mul_le_mul_of_nonneg_left (raw_lip hf smooth_ψ ψ_off hp hB hbr hD)
      (by positivity : 0 ≤ |Λ|/(2*r))).trans_eq ?_
    field_simp
  have hs := size_pos zero_lt_one
  have hR : ‖A R‖ ≤ 2*size 1*B*C*dist x y/R := by
    unfold A
    rw [avg_eq,avg_eq,← sub_div,norm_div,Real.norm_of_nonneg (sq_nonneg _)]
    refine (div_le_div_of_nonneg_right (raw_lip hf smooth_φ φ_off hr hB hb hC)
      (sq_nonneg R)).trans_eq ?_
    field_simp
  have hh : Tendsto (fun r => ‖A r‖) (𝓝[>] 0) (𝓝 (mass*dist (f x) (f y))) := by
    simpa only [A,← mul_sub,norm_mul,Real.norm_of_nonneg mass_pos.le,dist_eq_norm] using
      (hx.sub hy).norm
  apply le_of_tendsto hh
  filter_upwards [Ioc_mem_nhdsGT hr] with t ht'
  have hm := (convex_Ioc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le ht hd
    (right_mem_Ioc.mpr hr) ht'
  rw [norm_sub_rev (a := t),Real.norm_of_nonneg (sub_nonneg.mpr ht'.2)] at hm
  have hl := hm.trans (mul_le_mul_of_nonneg_left (sub_le_self R ht'.1.le) (by positivity))
  exact (norm_le_norm_sub_add (A t) (A R)).trans ((add_le_add hl hR).trans_eq (add_comm _ _))

end Polygon.Strict.Helm
