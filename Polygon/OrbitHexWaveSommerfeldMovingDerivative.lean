import Polygon.OrbitHexWaveSommerfeldMovingMoment

/-! A pointwise derivative with a local L² majorant is a strong derivative in ambient mass space. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


lemma ambient_limit {l : Filter ℝ} [l.IsCountablyGenerated]
    (A : ℝ → Ambient) (f : ℝ → Plane → ℂ)
    (hA : ∀ s, ∀ᵐ x ∂volume, A s x = f s x)
    (B : Plane → ℝ) (hB : Integrable (fun x => B x ^ 2))
    (hb : ∀ᶠ s in l, ∀ᵐ x ∂volume, ‖f s x‖ ≤ B x)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun s => f s x) l (𝓝 0)) :
    Tendsto (fun s => ‖A s‖) l (𝓝 0) := by
  let F := fun (s : ℝ) (x : Plane) => ‖f s x‖^2
  have he (s : ℝ) : (∫ x, F s x) = ‖A s‖^2 := by
    rw [ambient_norm]
    apply integral_congr_ae
    filter_upwards [hA s] with x hx
    rw [hx]
  have hm (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    ((Lp.aestronglyMeasurable (A s)).congr (hA s)).norm.pow 2
  have hi : Tendsto (fun s => ∫ x, F s x) l (𝓝 (∫ _x : Plane, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => B x^2)
      (Eventually.of_forall hm) ?_ hB ?_
    · filter_upwards [hb] with s hs
      filter_upwards [hs] with x hx
      rw [show F s x = ‖f s x‖^2 from rfl,Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    filter_upwards [hl] with x hx
    simpa using! hx.norm.pow 2
  simpa only [he,integral_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using! hi.sqrt

variable {U V : ℝ → Ambient} {u v : ℝ → Plane → ℂ} {B : Plane → ℝ}

theorem ambient_derivative (hu : ∀ s, ∀ᵐ x ∂volume, U s x = u s x)
    (hv : ∀ s, ∀ᵐ x ∂volume, V s x = v s x)
    (hd : ∀ s x, HasDerivAt (fun a => u a x) (v s x) s)
    (hB : Integrable (fun x => B x ^ 2))
    (hb : ∀ s ∈ Icc (t-1) (t+1), ∀ x, ‖v s x‖ ≤ B x) :
    HasDerivAt U (V t) t := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  let f := fun s x => _root_.slope (fun a : ℝ => u a x) t s - v t x
  refine ambient_limit (fun s => _root_.slope U t s - V t) f ?_ (fun x => 2 * B x) ?_ ?_ ?_
  · intro s
    simp only [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (U s - U t)) (V t),
      Lp.coeFn_smul ((s-t)⁻¹) (U s - U t),Lp.coeFn_sub (U s) (U t),
      hu s,hu t,hv t] with x he hs hz hu₁ hu₂ hv₁
    rw [he,Pi.sub_apply,hs,Pi.smul_apply,hz,Pi.sub_apply,hu₁,hu₂,hv₁]
    exact (congrArg (· - v t x) (slope_def_module (fun a => u a x) t s).symm)
  · simpa only [mul_pow] using! hB.const_mul (2^2 : ℝ)
  · have ht : t ∈ Icc (t-1) (t+1) := ⟨by linarith,by linarith⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1)),
      self_mem_nhdsWithin] with s hs hn
    have hn' := sub_ne_zero.mpr (show s ≠ t from hn)
    filter_upwards with x
    have he := (convex_Icc (t-1) (t+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (hd a x).hasDerivWithinAt) (fun a ha => hb a ha x) ht hs
    refine (norm_sub_le _ _).trans ?_
    rw [slope_def_module,norm_smul,norm_inv,show 2*B x = B x + B x by ring]
    exact add_le_add ((inv_mul_le_iff₀ (norm_pos_iff.mpr hn')).mpr
      (he.trans (mul_comm _ _).le)) (hb t ht x)
  filter_upwards with x
  simpa only [sub_self] using! ((hasDerivAt_iff_tendsto_slope.mp
    (hd t x)).sub_const (v t x))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

