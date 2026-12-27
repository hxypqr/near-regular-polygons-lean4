import Polygon.CapacityConvex

/-! Superposition of hinge functions by the layer cake formula for the
right derivative. This allows an unbounded density at the vertex. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter
open scoped ENNReal

def levels (h : ℝ → ℝ) (t : ℝ) := insert 0 {x ∈ Ioc (0:ℝ) edge | t < weight h x}
def knot (h : ℝ → ℝ) (t : ℝ) := sSup (levels h t)

variable {h : ℝ → ℝ}

lemma level_bound (h : ℝ → ℝ) (t : ℝ) : ∀ z ∈ levels h t, z ≤ edge := by
  rintro z (rfl|hz)
  · exact edge_pos.le
  · exact hz.1.2

lemma knot_mem (h : ℝ → ℝ) (t : ℝ) : knot h t ∈ Icc 0 edge :=
  ⟨le_csSup ⟨_,level_bound h t⟩ (mem_insert 0 _),
    csSup_le ⟨0,mem_insert 0 _⟩ (level_bound h t)⟩

lemma knot_anti (h : ℝ → ℝ) : Antitone (knot h) := by
  intro s t hst
  refine csSup_le ⟨0,mem_insert 0 _⟩ ?_
  intro z hz
  apply le_csSup (s := levels h s) ⟨_,level_bound h s⟩
  rcases hz with rfl|hz
  · exact Or.inl rfl
  · exact Or.inr ⟨hz.1,hst.trans_lt hz.2⟩

lemma level_length (H : Profile h) {x : ℝ} (hx : x ∈ Ioc 0 edge) (t : ℝ) :
    (volume.restrict (Ioc x edge)).real {a : ℝ | t < weight h a} = max (knot h t-x) 0 := by
  let A := {a : ℝ | t < weight h a} ∩ Ioc x edge
  have hl : Ioo x (knot h t) ⊆ A := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := exists_lt_of_lt_csSup ⟨0,mem_insert _ _⟩ (show y < sSup (levels h t) from hy.2)
    have hy' := hx.1.trans hy.1
    rcases hz with rfl|hz
    · exact (lt_asymm hy' hzy).elim
    have hye := hzy.le.trans hz.1.2
    exact ⟨hz.2.trans_le (decreasing H ⟨hy',hye⟩ hz.1 hzy.le),hy.1,hye⟩
  have hu : A ⊆ Ioc x (knot h t) := by
    intro y hy
    exact ⟨hy.2.1,le_csSup (s := levels h t) ⟨_,level_bound h t⟩
      (Or.inr ⟨⟨hx.1.trans hy.2.1,hy.2.2⟩,hy.1⟩)⟩
  have he : volume A = ENNReal.ofReal (knot h t-x) := by
    apply le_antisymm
    · simpa only [Real.volume_Ioc] using measure_mono (μ := volume) hu
    · simpa only [Real.volume_Ioo] using measure_mono (μ := volume) hl
  rw [measureReal_def,Measure.restrict_apply' measurableSet_Ioc]
  change (volume A).toReal = _
  rw [he,ENNReal.toReal_ofReal']

theorem representation (H : Profile h) {x : ℝ} (hx : x ∈ Ioc 0 edge) :
    h x = ∫ t in Ioi (0:ℝ), max (knot h t-x) 0 := by
  obtain ⟨hi,he⟩ := area H hx
  rw [intervalIntegral.integral_of_le hx.2] at he
  rw [← he,hi.1.integral_eq_integral_meas_lt]
  · simp_rw [level_length H hx]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact weight_pos H ⟨hx.1.trans hy.1,hy.2⟩

lemma zero_beyond (H : Profile h) {x : ℝ} (hx : x ∈ Ioc 0 edge)
    {t : ℝ} (ht : weight h x ≤ t) : knot h t ≤ x := by
  refine csSup_le ⟨0,mem_insert 0 _⟩ ?_
  rintro z (rfl|hz)
  · exact hx.1.le
  · by_contra! hz'
    exact hz.2.not_ge ((decreasing H hx hz.1 hz'.le).trans ht)

lemma kernel_integrable (H : Profile h) {x : ℝ} (hx : x ∈ Ioc 0 edge) :
    IntegrableOn (fun t => max (knot h t-x) 0) (Ioi (0:ℝ)) := by
  have hmeas : Measurable (fun t => max (knot h t-x) 0) :=
    ((knot_anti h).measurable.sub_const x).max measurable_const
  have hbound : Integrable (Set.indicator (Ioc 0 (weight h x)) (fun _ => edge)) volume :=
    (integrableOn_const (by simp : volume (Ioc 0 (weight h x)) ≠ ∞)).integrable_indicator
      measurableSet_Ioc
  refine hbound.integrableOn.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  by_cases h' : t ≤ weight h x
  · rw [indicator_of_mem (show t ∈ Ioc 0 (weight h x) from ⟨ht,h'⟩)]
    exact max_le ((sub_le_self _ hx.1.le).trans (knot_mem h t).2) edge_pos.le
  · rw [indicator_of_notMem (show t ∉ Ioc 0 (weight h x) from fun h => h' h.2)]
    exact max_le (sub_nonpos.mpr (zero_beyond H hx (not_le.mp h').le)) le_rfl

end Polygon.Capacity.Side
