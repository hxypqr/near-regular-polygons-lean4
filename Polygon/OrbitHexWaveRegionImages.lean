import Polygon.OrbitHexWaveRegionPull
import Polygon.OrbitHexWaveRegionReflection

/-! Exact spatial image formula for the physical Dirichlet cosine wave
of the half-plane, including spatial masks crossing its boundary. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real MeasureTheory Filter Set Tail Transfer Tangential Weierstrass CornerRate.Kernel

variable {S : Region} {θ b a : ℝ} {m : FilterMask} {c : Plane} {r δ : ℝ}

lemma free_integrable (ha : 0 < a) (z : Ambient) (hz : Integrable z volume) (x : Plane) :
    Integrable (fun y => (free.kernel a x y:ℂ) * z y) := by
  simp_rw [free_kernel]
  have hc : Continuous (fun y => gauss a x y) := by unfold gauss; fun_prop
  apply (hz.norm.const_mul (1/(4*π*a))).mono'
    (hc.measurable.complex_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable z))
  refine ae_of_all _ fun y => ?_
  change ‖(gauss a x y:ℂ) * z y‖ ≤ _
  rw [norm_mul,Complex.norm_real,gauss,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)) (norm_nonneg _)

lemma image_integral (hs : interior S.pts = {z | face θ z < b}) (ha : 0 < a)
    (hm : m.InBall c r) (v : Ambient) (x : Plane) :
    (∫ y, (S.kernel a x y:ℂ) * (m.multiplier v) y) =
      (interior S.pts).indicator (fun z =>
        (∫ y, (free.kernel a z y:ℂ) * ((S.trim m).multiplier v) y) -
        (∫ y, (free.kernel a (reflect θ b z) y:ℂ) * ((S.trim m).multiplier v) y)) x := by
  by_cases hx : x ∈ interior S.pts
  · have hu := (S.trim_in hm).integrable v
    rw [indicator_of_mem hx, ← integral_sub (free_integrable ha _ hu x)
      (free_integrable ha _ hu (reflect θ b x))]
    apply integral_congr_ae
    filter_upwards [m.clip_ae v,(S.trim m).clip_ae v] with y hy hz
    change (S.kernel a x y:ℂ) * m.clip v y =
      (free.kernel a x y:ℂ) * (S.trim m).clip v y -
      (free.kernel a (reflect θ b x) y:ℂ) * (S.trim m).clip v y
    rw [hy,hz,← sub_mul]
    by_cases h : y ∈ interior S.pts
    · rw [reflected_kernel hs ha (show face θ x < b by rwa [hs] at hx)
        (show face θ y < b by rwa [hs] at h),Complex.ofReal_sub]
      simp only [trim,indicator_of_mem h]
    rw [outside_right S a x h]
    simp [trim,indicator_of_notMem h]
  rw [indicator_of_notMem hx]
  simp [outside_left S a hx]

theorem wave_images (hs : interior S.pts = {z | face θ z < b})
    (hm : m.InBall c r) (hr : 0 < r) (v : Ambient) (t : ℝ) :
    S.wave m t v = S.oddPart (reflect θ b) (free.wave (S.trim m) t v) := by
  let e := reflect θ b
  let P := S.oddPart e
  let u := fun t => free.wave (S.trim m) t v
  have hc : Continuous u := free.wave_strong (S.trim_in hm) hr v
  have hb (s : ℝ) : ‖u s‖ ≤ 2*‖v‖ := free.wave_bound (S.trim_in hm) hr s v
  suffices H : Response S.kernel m v (fun s => P (u s)) from
    congrFun ((S.response hm hr v).unique H) t
  refine ⟨P.continuous.comp hc,fun s => by simp only [u,free.wave_abs (S.trim_in hm) hr],
    ⟨‖P‖ * (2*‖v‖),fun s => (P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb s) (norm_nonneg _))⟩,?_⟩
  intro a ha
  have hu : (∫ t, coeff a t • P (u t)) = P (∫ t, coeff a t • u t) := by
    simpa only [Function.comp_apply,map_smul] using P.integral_comp_comm (signal_integrable hc hb ha)
  rw [hu]
  have hf := free.heat_identity (S.trim_in hm) hr ha v
  filter_upwards [S.oddPart_ae e (∫ t, coeff a t • u t),hf,
    (preserving e).quasiMeasurePreserving.ae hf] with x hx h₁ h₂
  rw [image_integral hs ha hm v x,hx]
  by_cases h : x ∈ interior S.pts
  · rw [indicator_of_mem h,indicator_of_mem h]
    exact congrArg₂ (· - ·) h₁ h₂
  rw [indicator_of_notMem h,indicator_of_notMem h]

end Polygon.Hexagon.Packet.Spectral.Region
