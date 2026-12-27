import Polygon.CapacityHelmFamily

/-! # Strong L² convergence with a common Lipschitz constant -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set Metric MeasureTheory
open scoped Topology NNReal

theorem lip_mass_limit {w : ℕ → Strict.Scalar} {v : Strict.Scalar}
    (hw : Tendsto w atTop (𝓝 v)) {f : ℕ → Plane → ℝ} {g : Plane → ℝ}
    {C : ℝ≥0} (hf : ∀ i, LipschitzWith C (f i)) (hg : Continuous g)
    (h₁ : ∀ i, ⇑(w i) =ᵐ[volume] f i) (h₂ : ⇑v =ᵐ[volume] g) (x : Plane) :
    Tendsto (fun i => f i x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra he
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  obtain ⟨ψ,_,ht⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hw.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hd : ∀ᵐ y ∂volume, Tendsto (fun k => f (φ (ψ k)) y) atTop (𝓝 (g y)) := by
    filter_upwards [ht,h₂,ae_all_iff.mpr h₁] with y hy hy' ha
    rw [← hy']
    exact hy.congr' (Eventually.of_forall fun k => ha _)
  have hs : ∀ᶠ y in 𝓝 x, (C:ℝ) * dist x y + dist (g y) (g x) < ε / 2 := by
    apply (show Continuous (fun y => (C:ℝ) * dist x y + dist (g y) (g x)) from
      by fun_prop).continuousAt.eventually_lt_const
    simpa using half_pos hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (Measure.dense_of_ae hd x) δ hδ
  have h₀ : (C:ℝ) * dist x y + dist (g y) (g x) < ε / 2 :=
    hsub (mem_ball'.mpr hxy)
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp hy (ε/2) (half_pos hε)).exists
  apply hbad (ψ k)
  exact lt_of_le_of_lt (dist_triangle _ (f (φ (ψ k)) y) _) (by
    linarith [(hf (φ (ψ k))).dist_le_mul x y,dist_triangle (f (φ (ψ k)) y) (g y) (g x)])

end Polygon.Capacity.Dirichlet
