import Polygon.TwoModeDiameter

/-! # Compactness from a first-level bound and a positive spectral gap -/
noncomputable section
namespace Polygon
open Filter Topology Metric Real

/-- The sharp transverse bound supplies the strip input used in selection. -/
theorem sine_strip : Selection.StripBound := by
  intro K x v r hr hv hh
  have hs : 0 < 2*r := by positivity
  have he (y : Plane) (hy : y ∈ K.pts) :
      Trials.height (x - r • v) v y ∈ Set.Icc 0 (2*r) := by
    rw [Trials.height,show y - (x-r • v) = y-x + r • v by abel,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    obtain ⟨hl,hu⟩ := abs_le.mp (hh y hy)
    constructor <;> linarith
  have h := (div_le_iff₀ (sq_pos_of_pos hs)).mp (Trials.Slab.sharp_width hv hs he 0)
  have hp : (1:ℝ) ≤ π^2 := by nlinarith [Real.pi_gt_three]
  exact hp.trans (h.trans_eq (by ring))

theorem two_mode_inputs (R : Body) : TwoModeInputs R where
  simple := first_gap R
  continuous := fun hp => Selection.spectral_continuity scaled_inclusion hp
  trial := two_mode_diameter
  select := Selection.select (Selection.inradius sine_strip)

theorem two_mode_compact (K : ℕ → Body) {M δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in atTop, eigen (K i) 0 ≤ M ∧ δ ≤ eigen (K i) 1 - eigen (K i) 0) :
    ∃ W φ, StrictMono φ ∧ Approaches (K ∘ φ) W ∧
      ∀ j, Tendsto (fun i => eigen (K (φ i)) j) atTop (𝓝 (eigen W j)) := by
  have hc : ContinuousAt (fun s : ℝ => M / (1-s)^2 - M) 0 := by
    fun_prop (disch := norm_num)
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < 1 ∧ M / (1-s)^2 - M < δ/2 := by
    have h₁ : ∀ᶠ s in 𝓝 (0:ℝ), M / (1-s)^2 - M < δ/2 :=
      hc.eventually (gt_mem_nhds (by simpa using half_pos hδ))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,h₁.filter_mono nhdsWithin_le_nhds] with s hs h₁'
    exact ⟨hs.1,hs.2,h₁'⟩
  obtain ⟨s,hs,ht,hM⟩ := he.exists
  have hp := half_pos hδ
  have hdiam : ∀ᶠ i in atTop, eigen (K i) 0 ≤ M ∧
      diam (K i).pts ≤ √((π^2/s^2)/(δ/2)) := by
    filter_upwards [h] with i hi
    have hb : δ/2 ≤ eigen (K i) 1 - eigen (K i) 0 / (1-s)^2 := by
      have hd : (1-s)^2 ≤ 1 := by nlinarith
      have hu : 0 ≤ 1 / (1-s)^2 - 1 :=
        sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))).mpr (by simpa using hd))
      have hv := mul_le_mul_of_nonneg_right hi.1 hu
      simp only [mul_sub,mul_one_div,mul_one] at hv
      linarith only [hv,hi.2,hM]
    refine ⟨hi.1,Real.le_sqrt_of_sq_le ?_⟩
    rw [le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (two_mode_diameter _ s hs ht)
  obtain ⟨W,φ,hφ,hW⟩ := Selection.select (Selection.inradius sine_strip) K M _ hdiam
  exact ⟨W,φ,hφ,hW,Selection.spectral_continuity scaled_inclusion hW⟩

end Polygon
