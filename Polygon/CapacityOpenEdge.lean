import Polygon.CapacitySubseq

/-! Compact half-open subintervals determine the measure on an open
edge, independently of possible singularities at the endpoints. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter MeasureTheory
open scoped Topology ENNReal

lemma exhaust (a b : ℝ) :
    Ioc a b ∩ Ioo (0:ℝ) 1 = ⋃ j, Ioc (max a (tol j)) (min b (1-tol j)) := by
  ext x
  simp only [mem_inter_iff,mem_Ioc,mem_Ioo,mem_iUnion,max_lt_iff,le_min_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩,hx,hx'⟩
    have ht : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨j,hj,hj'⟩ := ((ht.eventually_lt_const hx).and
      (ht.eventually_lt_const (sub_pos.mpr hx'))).exists
    exact ⟨j,⟨ha,hj⟩,hb,by linarith⟩
  rintro ⟨j,⟨ha,hj⟩,hb,hj'⟩
  exact ⟨⟨ha,hb⟩,(tol_pos j).trans hj,by linarith [tol_pos j]⟩

lemma exhaust_mono (a b : ℝ) :
    Monotone (fun j => Ioc (max a (tol j)) (min b (1-tol j))) := by
  intro i j hij
  have ht : tol j ≤ tol i := by
    unfold tol
    gcongr
  exact Ioc_subset_Ioc (max_le_max le_rfl ht) (min_le_min le_rfl (sub_le_sub_left ht _))

theorem open_ext (μ ν : Measure ℝ) (hμ : μ (Ioo (0:ℝ) 1) < ⊤)
    (h : ∀ a b, 0 < a → a < b → b < 1 → μ (Ioc a b) = ν (Ioc a b)) :
    μ.restrict (Ioo 0 1) = ν.restrict (Ioo 0 1) := by
  apply Measure.ext_of_Ioc'
  · intro a b _
    rw [Measure.restrict_apply measurableSet_Ioc]
    exact (lt_of_le_of_lt (measure_mono inter_subset_right) hμ).ne
  intro a b _
  rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc,
    exhaust,(exhaust_mono a b).measure_iUnion,(exhaust_mono a b).measure_iUnion]
  refine iSup_congr fun j => ?_
  by_cases hj : max a (tol j) < min b (1-tol j)
  · exact h _ _ ((tol_pos j).trans_le (le_max_right ..)) hj
      ((min_le_right ..).trans_lt (sub_lt_self _ (tol_pos j)))
  simp only [Ioc_eq_empty hj,measure_empty]

end Polygon.Capacity.Side
