import Polygon.OrbitHexWaveSommerfeldAperture

/-! Smooth slab filters of the genuine sector wave as bounded operators. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone Tail Window

variable {C : Cutoff} {W : Slab} {t δ r : ℝ} (S : Region)
    {m : FilterMask} {c : Plane} {f : ℝ → ℂ}

lemma filtered_integrable (hm : m.InBall c r) (hr : 0 < r)
    (hf : Integrable f) (h t : ℝ) (v : Ambient) :
    Integrable (fun τ => f τ • S.wave m (t+2*π*h*τ) v) := by
  refine (hf.norm.mul_const (2*‖v‖)).mono' ?_ ?_
  · exact hf.aestronglyMeasurable.smul (((S.wave_strong hm hr v).comp
      (show Continuous (fun τ => t+2*π*h*τ) by fun_prop)).aestronglyMeasurable)
  filter_upwards with τ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (S.wave_bound hm hr _ v) (norm_nonneg _)

def filtered (hm : m.InBall c r) (hr : 0 < r) (hf : Integrable f)
    (h t : ℝ) : Operators Ambient := by
  let L : Ambient →ₗ[ℂ] Ambient := {
    toFun := fun v => ∫ τ, f τ • S.wave m (t+2*π*h*τ) v
    map_add' := by
      intro x y
      simp only [map_add,smul_add]
      exact integral_add (S.filtered_integrable hm hr hf h t x)
        (S.filtered_integrable hm hr hf h t y)
    map_smul' := by
      intro a x
      have he (τ : ℝ) : f τ • S.wave m (t+2*π*h*τ) (a • x) =
          a • (f τ • S.wave m (t+2*π*h*τ) x) := by rw [map_smul,smul_comm a]
      simp only [he,RingHom.id_apply]
      exact integral_smul _ _ }
  refine L.mkContinuous ((∫ τ, ‖f τ‖)*2) ?_
  intro v
  rw [mul_assoc,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const _) (ae_of_all _ fun τ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (S.wave_bound hm hr _ v) (norm_nonneg _))

lemma filtered_apply (hm : m.InBall c r) (hr : 0 < r) (hf : Integrable f) (h t : ℝ)
    (v : Ambient) : S.filtered hm hr hf h t v = ∫ τ, f τ • S.wave m (t+2*π*h*τ) v := rfl

lemma filtered_sharp (hm : m.InBall c r) (hr : 0 < r)
    (hc : Away C) (hd : 0 < δ) (h t : ℝ) :
    S.filtered hm hr (sharp_int hc h δ) h t = S.window m hc h δ t := by
  ext1 v
  rw [S.window_formula hm hr hd,filtered_apply,← integral_indicator (near_measurable h δ)]
  apply integral_congr_ae
  filter_upwards with τ
  by_cases hτ : τ ∈ near h δ <;> simp [sharp,hτ]

lemma filtered_gap (hm : m.InBall c r) (hr : 0 < r)
    {g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (h t : ℝ) :
    ‖S.filtered hm hr hf h t - S.filtered hm hr hg h t‖ ≤
      (∫ τ, ‖f τ - g τ‖)*2 := by
  have he : S.filtered hm hr hf h t - S.filtered hm hr hg h t =
      S.filtered hm hr (hf.sub hg) h t := by
    ext1 v
    rw [_root_.sub_apply,filtered_apply,filtered_apply,filtered_apply,
      ← integral_sub (S.filtered_integrable hm hr hf h t v) (S.filtered_integrable hm hr hg h t v)]
    apply integral_congr_ae
    filter_upwards with τ
    exact (sub_smul (f τ) (g τ) _).symm
  rw [he]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (integral_nonneg fun _ => norm_nonneg _) (by norm_num))
  intro v
  rw [mul_assoc,← integral_mul_const,filtered_apply]
  exact norm_integral_le_of_norm_le ((hf.sub hg).norm.mul_const _) (ae_of_all _ fun τ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (S.wave_bound hm hr _ v) (norm_nonneg _))

def smoothWindow (hm : m.InBall c r) (hr : 0 < r) (W : Slab) (hc : Away C)
    (h t : ℝ) : Operators Ambient :=
  S.filtered hm hr (envelope_integrable W hc h t) h t

theorem smooth_rapid (ht : W.Captures t) (hc : Away C) (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (Q : Region) {m : FilterMask} {c : Plane} {r : ℝ}
      (hm : m.InBall c r) (hr : 0 < r) (h : ℝ), 0 < h →
        ‖Q.window m hc h δ t - Q.smoothWindow hm hr W hc h t‖ ≤ M*h^k := by
  obtain ⟨M,hM,he⟩ := aperture ht hc hd k
  refine ⟨M*2,by positivity,fun Q _ _ _ hm hr h hh => ?_⟩
  rw [← Q.filtered_sharp hm hr hc hd,smoothWindow,mul_right_comm M]
  exact (Q.filtered_gap hm hr _ _ h t).trans
    (mul_le_mul_of_nonneg_right (he h hh) (by norm_num))

end Polygon.Hexagon.Packet.Spectral.Region

