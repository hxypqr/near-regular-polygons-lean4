import Polygon.CapacityRemoved

/-! Restriction to an actual difference of sets in the local plane
gives the same measure on the ambient disk as integration up to the
lower section of the body. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter Set MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {K : ℕ → Set (ℝ × ℝ)}

def physicalPanel (e : ℝ × ℝ → Ω) (K : Set (ℝ × ℝ)) (G : ℝ → ℝ → ℝ) (a b d : ℝ) : Measure Ω :=
  (((volume.prod volume).restrict (removed K a b d)).withDensity
    (fun p => (coeff G p : ℝ≥0∞))).map e

theorem Sections.panel_eq (h : Sections K) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (e : ℕ → ℝ × ℝ → Ω) (G : ℕ → ℝ → ℝ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ Ioo (0:ℝ) r, ∀ᶠ i in atTop,
      panel (e i) (G i) (height (K i)) a b = physicalPanel (e i) (K i) (G i) a b d ∧
      region (height (K i)) a b ⊆ Ioc a b ×ˢ Ioc 0 d := by
  obtain ⟨r,hr,he⟩ := h.removed_ae ha hab hb
  refine ⟨r,hr,fun d hd => ?_⟩
  have ht := Metric.tendstoUniformlyOn_iff.mp (h.thin ha hab hb) _ hd.1
  filter_upwards [he d hd,ht] with i hi hu
  constructor
  · rw [panel,physicalPanel,Measure.restrict_congr_set hi]
  intro p hp
  have hx := hu p.1 (Ioc_subset_Icc_self hp.1)
  rw [Real.dist_eq,zero_sub,abs_neg] at hx
  exact ⟨hp.1,hp.2.1,hp.2.2.trans ((le_abs_self _).trans hx.le)⟩

end Polygon.Capacity.Side
