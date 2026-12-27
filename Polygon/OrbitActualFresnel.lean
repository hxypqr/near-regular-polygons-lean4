import Polygon.OrbitActualParabola

/-! Fourier inversion of a one-dimensional quadratic phase with a transverse parameter. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Planar
open Real Filter Topology MeasureTheory Set Hexagon.Packet FourierTransform
open scoped ContDiff SchwartzMap InnerProductSpace FourierTransform
variable {D t s : ℝ}

def damp (t u y : ℝ) := Complex.exp (-(radius 1 t u)⁻¹ * (y : ℂ)^2)
def dual (t u v : ℝ) := Complex.exp (-(↑(2*π*v):ℂ)^2 * radius 1 t u / 4)

lemma damp_transform (t : ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    (∫ s, phase (2*π*v*s) * damp t u s) = root 1 t u * dual t u v := by
  have he := fourierIntegral_gaussian (radius_pos 1 t hu) (↑(2*π*v):ℂ)
  rw [←show _ = root 1 t u * dual t u v from
      (show ((π:ℂ) / (radius 1 t u)⁻¹) ^ ((1:ℂ) / 2) *
          Complex.exp (-(↑(2*π*v):ℂ)^2 / (4 * (radius 1 t u)⁻¹)) =
          root 1 t u * dual t u v by
        simp only [root,dual,div_eq_mul_inv,mul_inv_rev,inv_inv]
        ring_nf)]
  rw [←he]
  apply integral_congr_ae
  filter_upwards with s
  unfold phase damp
  push_cast
  ring_nf

lemma damp_bound (t : ℝ) {u : ℝ} (hu : 0 < u) (s : ℝ) : ‖damp t u s‖ ≤ 1 := by
  rw [damp,Complex.norm_exp,Real.exp_le_one_iff,neg_mul,Complex.neg_re,neg_nonpos,
    ←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
  exact mul_nonneg (radius_pos 1 t hu).le (sq_nonneg _)

lemma dual_bound (t : ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) : ‖dual t u v‖ ≤ 1 := by
  rw [dual,Complex.norm_exp,Real.exp_le_one_iff,←Complex.ofReal_pow,←Complex.ofReal_neg,
    show (4:ℂ) = ↑(4:ℝ) by norm_num,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re]
  have : (radius 1 t u).re = u := by simp [radius]
  rw [this]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) hu.le) (by norm_num)

lemma damp_zero (ht : 0 < t) (s : ℝ) :
    damp t 0 s = phase (s^2/(2*t)) := by
  unfold damp phase radius
  congr 1
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hi := Complex.I_ne_zero
  push_cast
  simp only [zero_add]
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma dual_zero (t D : ℝ) (ξ : Plane) :
    phase (2*π*(ξ 0*D)) * dual t 0 (ξ 1) =
      phase (2*π*(ξ 0*D - π*(ξ 1)^2*t)) := by
  unfold dual phase radius
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem damped (a : 𝓢(Plane,ℂ)) (D t : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ s, damp t u s * a !₂[D,s]) =
      root 1 t u * ∫ ξ : Plane, phase (2*π*(ξ 0*D)) * dual t u (ξ 1) * (𝓕 a) ξ := by
  let f := fun (s : ℝ) (ξ : Plane) =>
    damp t u s * (phase (2*π*(ξ 0*D + ξ 1*s)) * (𝓕 a) ξ)
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    have h₁ : Integrable (damp t u) := integrable_cexp_neg_mul_sq (radius_pos 1 t hu)
    have h₂ : Continuous (Function.uncurry f) := by
      unfold Function.uncurry f damp phase
      fun_prop
    refine (h₁.mul_prod (𝓕 a).integrable).norm.mono' h₂.aestronglyMeasurable ?_
    filter_upwards with p
    simp only [Function.uncurry,f,norm_mul,norm_phase,one_mul,le_refl]
  calc
    _ = ∫ s, ∫ ξ, f s ξ := by
      apply integral_congr_ae
      filter_upwards with s
      rw [synthesis,←integral_const_mul]
    _ = ∫ ξ, ∫ s, f s ξ := integral_integral_swap hi
    _ = _ := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      have hf : (fun s => f s ξ) = fun s => (phase (2*π*((ξ 0)*D)) * (𝓕 a) ξ) *
          (phase (2*π*(ξ 1)*s) * damp t u s) := by
        funext s
        unfold f
        rw [mul_add,←mul_assoc _ (ξ 1) s]
        simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
        ring
      rw [hf,integral_const_mul,damp_transform _ hu]
      ring

theorem inversion (a : 𝓢(Plane,ℂ)) (D : ℝ)
    (hi : Integrable (fun s : ℝ => a !₂[D,s])) (ht : 0 < t) :
    (∫ s, phase (s^2/(2*t)) * a !₂[D,s]) =
      ((↑(√(2*π*t)):ℂ) * phase (π/4)) * transfer a (D,t) := by
  have h₁ : Tendsto (fun u => ∫ s, damp t u s * a !₂[D,s]) (𝓝[>] 0)
      (𝓝 (∫ s, phase (s^2/(2*t)) * a !₂[D,s])) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖a !₂[D,s]‖)
      (Eventually.of_forall fun u =>
        (show Continuous (damp t u) by unfold damp;fun_prop).aestronglyMeasurable.mul
          hi.aestronglyMeasurable) ?_ hi.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards with s
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (damp_bound _ hu _)
    filter_upwards with s
    rw [←damp_zero ht]
    have hx : ContinuousAt (fun u => damp t u s) 0 := by
      have hr : ContinuousAt (fun u => (radius 1 t u)⁻¹) 0 :=
        (show ContinuousAt (radius 1 t) 0 by unfold radius;fun_prop).inv₀
          (radius_ne (m:=0) (.inl 0) ht)
      unfold damp
      fun_prop
    exact (hx.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  have h₂ : Tendsto (fun u => ∫ ξ : Plane,
      phase (2*π*(ξ 0*D)) * dual t u (ξ 1) * (𝓕 a) ξ) (𝓝[>] 0)
      (𝓝 (transfer a (D,t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖(𝓕 a) ξ‖)
      (Eventually.of_forall fun u => Continuous.aestronglyMeasurable (by
        unfold dual phase;fun_prop)) ?_ (𝓕 a).integrable.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards with ξ
      rw [norm_mul,norm_mul,norm_phase,one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (dual_bound _ hu _)
    filter_upwards with ξ
    rw [←dual_zero]
    have hx : ContinuousAt (fun u => dual t u (ξ 1)) 0 := by unfold dual radius;fun_prop
    exact (tendsto_const_nhds.mul (hx.tendsto.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds
  have hr := root_zero (m:=0) (.inl 0) ht
  simp only [sign,one_mul] at hr
  rw [←hr]
  have hc : ContinuousAt (root 1 t) 0 := root_continuous (m:=0) (.inl 0) ht
  refine tendsto_nhds_unique h₁ (((hc.tendsto.mono_left nhdsWithin_le_nhds).mul h₂).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (damped a D t hu).symm

end Polygon.Transfer.NormalForm.Cone.Planar
