import Polygon.SimpleBase

/-! A logarithmic oscillation argument for simplicity of the ground state.
The transforms of two opposite signs drift arbitrarily far apart even
though their integrated translation differences stay bounded. -/
noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Topology Real
open scoped ContDiff

def stretch (a : ℝ) (u : Plane → ℝ) := Real.arsinh ∘ (a⁻¹ • u)

lemma stretch_smooth {u : Plane → ℝ} (hu : Trials.Smooth u) (a : ℝ) :
    Trials.Smooth (stretch a u) :=
  ⟨Real.contDiff_arsinh.comp (hu.scale a⁻¹).cd, (hu.scale a⁻¹).cp.comp_left Real.arsinh_zero⟩

lemma stretch_derivative {u : Plane → ℝ} (hu : Trials.Smooth u) {a : ℝ}
    (ha : 0 < a) (x : Plane) :
    ‖fderiv ℝ (stretch a u) x‖^2 = ‖fderiv ℝ u x‖^2 / ((u x)^2 + a^2) := by
  have hd := ((hu.scale a⁻¹).cd.differentiable (by simp) x).hasFDerivAt
  have h := ((Real.hasDerivAt_arsinh _).comp_hasFDerivAt x hd).fderiv
  unfold stretch
  rw [h, fderiv_const_smul (hu.cd.differentiable (by simp) x),norm_smul,norm_smul,
    Pi.smul_apply,smul_eq_mul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  ring

lemma stretch_separation {a u v : ℕ → ℝ} {x y : ℝ} (ha : ∀ i, 0 < a i)
    (ha' : Tendsto a atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 x))
    (hv : Tendsto v atTop (𝓝 y)) (hx : 0 < x) (hy : y < 0) (M : ℝ) :
    ∀ᶠ i in atTop, M ≤ |arsinh ((a i)⁻¹ * v i) - arsinh ((a i)⁻¹ * u i)| := by
  have ht : Tendsto (fun i => a i * sinh M) atTop (𝓝 0) := by
    simpa using ha'.mul_const (sinh M)
  filter_upwards [ht.eventually_lt hu hx,hv.eventually (gt_mem_nhds hy)] with i h1 h2
  have h' : M < arsinh ((a i)⁻¹ * u i) := by
    have hlt := arsinh_lt_arsinh.mpr ((lt_inv_mul_iff₀ (ha i)).mpr h1)
    rwa [arsinh_sinh] at hlt
  have h'' : arsinh ((a i)⁻¹ * v i) < 0 := by
    have hlt := arsinh_lt_arsinh.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr (ha i)) h2)
    rwa [arsinh_zero] at hlt
  exact le_trans (by linarith) (neg_le_abs _)

lemma oscillation {A : Set Plane} (hA : IsCompact A) (hp : 0 < volume A)
    {d : ℕ → Plane → ℝ} (hd : ∀ i, Continuous (d i)) (hn : ∀ i x, 0 ≤ d i x)
    (hl : ∀ M : ℝ, ∀ᵐ x ∂volume.restrict A, ∀ᶠ i in atTop, M ≤ d i x)
    (C : ℝ) (hb : ∀ i, (∫ x in A, d i x) ≤ C) : False := by
  have ha : 0 < volume.real A := ENNReal.toReal_pos hp.ne' hA.measure_ne_top
  let M := (|C|+1) / volume.real A
  have hm : 0 < M := by unfold M; positivity
  have ht : Tendsto (fun i => ∫ x in A, min M (d i x)) atTop (𝓝 (∫ _ in A, M)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · intro i
      exact (continuous_const.min (hd i)).aestronglyMeasurable
    · exact integrableOn_const hA.measure_ne_top
    · intro i
      filter_upwards with x
      rw [Real.norm_of_nonneg (le_min hm.le (hn i x))]
      exact min_le_left _ _
    · filter_upwards [hl M] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun i hi => (min_eq_left hi).symm)
  have hle : (∫ _ in A, M) ≤ C := by
    apply le_of_tendsto ht
    filter_upwards with i
    apply le_trans _ (hb i)
    exact integral_mono ((continuous_const.min (hd i)).continuousOn.integrableOn_compact hA)
      ((hd i).continuousOn.integrableOn_compact hA) (fun _ => min_le_right _ _)
  rw [setIntegral_const,smul_eq_mul] at hle
  unfold M at hle
  rw [mul_div_cancel₀ _ ha.ne'] at hle
  linarith [le_abs_self C]

theorem no_sign_change {K : Body} (energy : LocalLogBound K)
    (translate : CrossingEstimate K) (seq : ChangingSequence K) : False := by
  obtain ⟨u,a,z,h,hu,hs,hm,hp,ha,ht,he,hl,hcross⟩ := seq
  obtain ⟨A,S,hA,hpos,hsub,hS,hint,hbound⟩ := translate z h hcross
  obtain ⟨C,hC⟩ := energy S hS hint
  let g (i) := stretch (a i) (u i)
  let d (i) := fun x => |g i (x+h) - g i x|
  have hg (i) : Trials.Smooth (g i) := stretch_smooth (hu i) _
  have hd (i) : Continuous (d i) :=
    (((hg i).cd.continuous.comp (continuous_id.add continuous_const)).sub
      (hg i).cd.continuous).abs
  apply oscillation hA hpos hd (fun i x => abs_nonneg _) _ (‖h‖ * (volume.real S + C))
  · intro i
    apply (hbound (g i) (hg i)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply add_le_add_right
    unfold g
    simp_rw [stretch_derivative (hu i) (hp i)]
    exact hC _ _ (hu i) (hs i) (hm i) (hp i) (ha i) (he i)
  · intro M
    have hr := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hl
    filter_upwards [ae_restrict_mem hA.measurableSet,ae_restrict_of_ae hl,ae_restrict_of_ae hr]
      with x hx hx' hy
    obtain ⟨_,_,hxz,hyz⟩ := hsub hx
    exact stretch_separation hp ht hx' hy hxz hyz M

end Polygon.Strict
