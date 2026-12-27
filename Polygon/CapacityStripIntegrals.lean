import Polygon.CapacitySubseq

/-! Identification of the limiting side masses using the normalized
strip areas on compact subintervals. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Metric Filter MeasureTheory
open scoped Topology

variable {a b : ℝ} {F : ℕ → ℝ → ℝ} {φ : ℕ → ℕ} {h w : ℝ → ℝ}

lemma Graph.integrals (H : Graph F) (hφ : StrictMono φ)
    (ht : TendstoLocallyUniformlyOn (F ∘ φ) h atTop (Ioo 0 1))
    (hw : ContinuousOn w (Ioo 0 1)) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Tendsto (fun j => ∫ x in a..b, w x * F (φ j) x) atTop
      (𝓝 (∫ x in a..b, w x * h x)) := by
  have hsub : Icc a b ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo ha hb
  obtain ⟨r,hr,hre,ha',hb'⟩ :=
    between ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩
  obtain ⟨C,hC⟩ := H.mass r hr hre
  let d := (r-max (dist a edge) (dist b edge))/2
  have hd : 0 < d := half_pos (sub_pos.mpr (max_lt ha' hb'))
  have hs : Icc a b ⊆ ball edge (r-d) := by
    have h₁ := le_max_left (dist a edge) (dist b edge)
    have h₂ := le_max_right (dist a edge) (dist b edge)
    have hmax : max (dist a edge) (dist b edge) < r-d := by
      unfold d at *
      linarith only [hd]
    have hl := h₁.trans_lt hmax
    have hu := h₂.trans_lt hmax
    rw [Real.dist_eq,abs_lt] at hl hu
    rw [Real.ball_eq_Ioo]
    exact Icc_subset_Ioo (by linarith only [hl.1]) (by linarith only [hu.2])
  have hs' : ball edge (r-d) ⊆ Icc (edge-r) (edge+r) := by
    rw [Real.ball_eq_Ioo]
    exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.mono hsub)
  simp_rw [intervalIntegral.integral_of_le hab.le]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * (C/(2*d)))
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hφ.tendsto_atTop.eventually hC] with j hj
    have hc := (hj.convex.subset hs' (convex_ball ..)).continuousOn isOpen_ball
    exact (((hw.mono hsub).mul (hc.mono hs)).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [hφ.tendsto_atTop.eventually hC] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul]
    have hxx := Ioc_subset_Icc_self hx
    exact mul_le_mul (hM x hxx) (hj.abs_bound hd (mem_ball.mp (hs hxx)))
      (norm_nonneg _) ((norm_nonneg _).trans (hM x hxx))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (ht.tendsto_at (hsub (Ioc_subset_Icc_self hx))).const_mul _

end Polygon.Capacity.Side
