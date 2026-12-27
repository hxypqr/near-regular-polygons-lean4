import Polygon.CapacityGraphMeasure

/-! The local first-moment bound follows from convergence of the
weighted strip integrals and positivity of the weight inside each edge. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {η : Measure ℝ} {q : ℝ → ℝ}

/-- Convexity and nonnegativity are required only eventually on each
interior interval. A moving contact point approaches the midpoint. -/
structure Contact (F : ℕ → ℝ → ℝ) : Prop where
  interior : ∀ r, 0 < r → r < edge → ∀ᶠ i in atTop,
    ConvexOn ℝ (Icc (edge-r) (edge+r)) (F i) ∧
      (∀ x ∈ Icc (edge-r) (edge+r), 0 ≤ F i x)
  touch : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 edge) ∧ ∀ᶠ i in atTop, F i (t i) = 0

theorem Contact.graph (H : Contact F) (hq : Hinge.Weight q) (hm : StripMass q F η) : Graph F where
  contact := H.touch
  mass := by
    intro r hr hre
    obtain ⟨R,hrR,hR⟩ := exists_between hre
    have ha : 0 < edge-r := sub_pos.mpr hre
    have hb : edge+r < 1 := by unfold edge at hre ⊢; linarith
    have hab : edge-r < edge+r := by linarith
    have hs := Icc_subset_Ioo ha hb
    have hw : ContinuousOn (fun x => q (fold x)) (Icc (edge-r) (edge+r)) :=
      hq.cont.comp fold_cont.continuousOn (fun _ hx => Ioc_subset_Icc_self (fold_interior (hs hx)))
    obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hw
    have hx' := fold_interior (hs hx)
    have hp := hq.pos _ hx'.1 hx'.2
    let C := η.real (Ioc (edge-r) (edge+r)) + 1
    refine ⟨C / q (fold x),?_⟩
    filter_upwards [H.interior R (hr.trans hrR) hR,
      (hm _ _ ha hab hb).eventually_lt_const (by unfold C; linarith : η.real _ < C)] with i hi hC
    have hsub : Icc (edge-r) (edge+r) ⊆ Ioo (edge-R) (edge+R) :=
      Icc_subset_Ioo (by linarith) (by linarith)
    have hc := ((hi.1.subset Ioo_subset_Icc_self (convex_Ioo ..)).continuousOn isOpen_Ioo).mono hsub
    have hn : ∀ y ∈ Icc (edge-r) (edge+r), 0 ≤ F i y :=
      fun _ hy => hi.2 _ (Ioo_subset_Icc_self (hsub hy))
    have hi' := hc.intervalIntegrable_of_Icc hab.le (μ := volume)
    refine ⟨hi.1.subset (hsub.trans Ioo_subset_Icc_self) (convex_Icc ..),hn,hi',?_⟩
    rw [le_div_iff₀' hp,← intervalIntegral.integral_const_mul]
    exact le_trans (intervalIntegral.integral_mono_on hab.le (hi'.const_mul _)
      ((hw.mul hc).intervalIntegrable_of_Icc hab.le)
      (fun _ hy => mul_le_mul_of_nonneg_right (hmin hy) (hn _ hy))) hC.le

end Polygon.Capacity.Side
