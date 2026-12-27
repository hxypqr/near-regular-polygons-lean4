import Polygon.OrbitHexWaveCosineRoll
import Polygon.OrbitHexWaveSommerfeldTestOperator

/-! An arbitrary time aperture on the Dirichlet mass space. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone Tail

variable {C : Cutoff} {W : Slab} {t δ : ℝ} (K : Body) {f : ℝ → ℂ}

lemma filtered_integrable (hf : Integrable f) (h t : ℝ) (v : Mass K) :
    Integrable (fun τ => f τ • doubleCos K (t+2*π*h*τ) v) := by
  refine (hf.norm.mul_const (2*‖v‖)).mono' ?_ ?_
  · exact hf.aestronglyMeasurable.smul (((doubleCos_continuous K v).comp
      (show Continuous (fun τ => t+2*π*h*τ) by fun_prop)).aestronglyMeasurable)
  filter_upwards with τ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (doubleCos_norm K v _) (norm_nonneg _)

def filtered (hf : Integrable f)
    (h t : ℝ) : Operators (Mass K) := by
  let L : Mass K →ₗ[ℂ] Mass K := {
    toFun := fun v => ∫ τ, f τ • doubleCos K (t+2*π*h*τ) v
    map_add' := by
      intro x y
      simp only [map_add,smul_add]
      exact integral_add (filtered_integrable K hf h t x)
        (filtered_integrable K hf h t y)
    map_smul' := by
      intro a x
      have he (τ : ℝ) : f τ • doubleCos K (t+2*π*h*τ) (a • x) =
          a • (f τ • doubleCos K (t+2*π*h*τ) x) := by rw [map_smul,smul_comm a]
      simp only [he,RingHom.id_apply]
      exact integral_smul _ _ }
  refine L.mkContinuous ((∫ τ, ‖f τ‖)*2) ?_
  intro v
  rw [mul_assoc,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const _) (ae_of_all _ fun τ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (doubleCos_norm K v _) (norm_nonneg _))

lemma filtered_apply (hf : Integrable f) (h t : ℝ)
    (v : Mass K) : filtered K hf h t v = ∫ τ, f τ • doubleCos K (t+2*π*h*τ) v := rfl

lemma filtered_gap
    {g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (h t : ℝ) :
    ‖filtered K hf h t - filtered K hg h t‖ ≤
      (∫ τ, ‖f τ - g τ‖)*2 := by
  have he : filtered K hf h t - filtered K hg h t =
      filtered K (hf.sub hg) h t := by
    ext1 v
    rw [_root_.sub_apply,filtered_apply,filtered_apply,filtered_apply,
      ← integral_sub (filtered_integrable K hf h t v) (filtered_integrable K hg h t v)]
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
    exact mul_le_mul_of_nonneg_left (doubleCos_norm K v _) (norm_nonneg _))

def smooth (W : Slab) (hc : Away C) (h t : ℝ) :=
  filtered K (envelope_integrable W hc h t) h t

lemma sharp_eq (hc : Away C) (h δ t : ℝ) :
    filtered K (sharp_int hc h δ) h t = travel K hc h δ t := by
  ext1 v
  rw [travel,localCos,superposition_apply,filtered_apply,← integral_indicator (near_measurable h δ)]
  apply integral_congr_ae
  filter_upwards with τ
  by_cases hτ : τ ∈ near h δ <;> simp [sharp,hτ,density]

theorem rapid_smooth (ht : W.Captures t) (hc : Away C) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (Q : Body) (h : ℝ), 0 < h →
      ‖U Q t * band Q C h - smooth Q W hc h t‖ ≤ M*h^k := by
  obtain ⟨B,hB,hb⟩ := rapid_local hc zero_lt_one k
  obtain ⟨M,hM,he⟩ := aperture ht hc zero_lt_one k
  refine ⟨B+M*2,by positivity,fun Q h hh => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (travel Q hc h 1 t) _).trans ?_
  rw [add_mul]
  refine add_le_add (hb Q t h hh) ?_
  rw [← sharp_eq,smooth,mul_right_comm M]
  exact (filtered_gap Q _ _ h t).trans
    (mul_le_mul_of_nonneg_right (he h hh) (by norm_num))

end Polygon.Hexagon.Packet.Spectral.Window

