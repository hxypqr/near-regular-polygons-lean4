import Polygon.OrbitSectorModes
import Polygon.CornerRateKernelTime

/-! # Polar integration on the physical cone in squared-radius coordinates -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Tangential Construction

def polar (p : ℝ × ℝ) := (-(sqrt p.2 * sin p.1), -(sqrt p.2 * cos p.1))

private def derivPolar (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-(sqrt p.2*cos p.1), -(sin p.1/(2*sqrt p.2));
       sqrt p.2*sin p.1, -(cos p.1/(2*sqrt p.2))]).toContinuousLinearMap

variable {δ : ℝ} {p : ℝ × ℝ}

private lemma polar_deriv (hp : 0 < p.2) : HasFDerivAt polar (derivPolar p) p := by
  have hr := ((hasDerivAt_id' p.2).sqrt hp.ne').comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜:=ℝ))
  have h₁ := (hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜:=ℝ))
  have h₂ := (hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜:=ℝ))
  unfold derivPolar
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (hr.mul h₁).neg (hr.mul h₂).neg using 1
  apply ContinuousLinearMap.ext
  intro q
  ext <;> simp [smul_smul] <;> ring_nf

private lemma polar_det (hp : 0 < p.2) : (derivPolar p).det = 1/2 := by
  have hs := sqrt_pos_of_pos hp
  simp only [derivPolar,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  field_simp
  linear_combination sin_sq_add_cos_sq p.1

lemma make_polar (p : ℝ × ℝ) : Kernel.makePlane (polar p) = point p.1 p.2 := by
  ext i
  fin_cases i
  · exact (xy_zero _ _).symm
  · exact (xy_one _ _).symm

private lemma make_embedding : MeasurableEmbedding Kernel.makePlane := by
  apply Measurable.measurableEmbedding Kernel.preserves.measurable
  exact (WithLp.toLp_injective 2).comp MeasurableEquiv.finTwoArrow.symm.injective

lemma wall_separate (hd : δ ∈ Ioo 0 π) {x y : Plane}
    (h₀ : face 0 x = face 0 y) (hδ : face δ x = face δ y) : x = y := by
  exact Tangential.pair_injective (by rw [sub_zero]; exact sin_pos_of_pos_of_lt_pi hd.1 hd.2) h₀ hδ

def walls (δ : ℝ) (x : Plane) := (-face 0 x,-face δ x)

lemma walls_eq (δ : ℝ) (p : ℝ × ℝ) :
    walls δ (point p.1 p.2) = Angle.distances δ p := by
  simp [walls,face_point,Angle.distances]

lemma point_onto (hd : δ ∈ Ioo 0 π) {x : Plane} (hx : x ∈ cone δ) :
    ∃ p ∈ Angle.sector δ, point p.1 p.2 = x := by
  have hw : walls δ x ∈ Ioi 0 ×ˢ Ioi 0 := by
    change 0 < -face 0 x ∧ 0 < -face δ x
    exact ⟨neg_pos.mpr hx.1,neg_pos.mpr hx.2⟩
  obtain ⟨p,hp,he⟩ := (Angle.distance_bij hd).surjOn hw
  rw [← walls_eq,walls,walls,Prod.mk.injEq,neg_inj,neg_inj] at he
  exact ⟨p,hp,wall_separate hd he.1 he.2⟩

lemma polar_bij (hd : δ ∈ Ioo 0 π) :
    BijOn polar (Angle.sector δ) (Kernel.makePlane ⁻¹' cone δ) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [mem_preimage,make_polar]
    exact point_mem hd hp.1 hp.2
  · intro p hp q hq he
    have h := congrArg Kernel.makePlane he
    rw [make_polar,make_polar] at h
    exact (Angle.distance_bij hd).injOn hp hq (by rw [← walls_eq,← walls_eq,h])
  intro z hz
  obtain ⟨p,hp,h⟩ := point_onto hd hz
  exact ⟨p,hp,make_embedding.injective (by rw [make_polar]; exact h)⟩

theorem polar_integral (hd : δ ∈ Ioo 0 π) {f : Plane → ℝ}
    (hi : Integrable f volume) :
    (∫ z in cone δ, f z) =
      (π-δ)/2 * ∫ v in Ioi (0:ℝ), ∫ b, f (eval δ v b) ∂unit := by
  have hp := sub_pos.mpr hd.2
  have hm : MeasurableSet (Angle.sector δ) := measurableSet_Ioo.prod measurableSet_Ioi
  have hf (p) (hp : p ∈ Angle.sector δ) :
      HasFDerivWithinAt polar (derivPolar p) (Angle.sector δ) p :=
    (polar_deriv hp.2).hasFDerivWithinAt
  have h := polar_bij hd
  have hg : IntegrableOn (f ∘ Kernel.makePlane) (polar '' Angle.sector δ) (volume.prod volume) :=
    (Kernel.preserves.integrable_comp_emb make_embedding |>.mpr hi).integrableOn
  have hh := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume.prod volume) hm hf h.injOn (f ∘ Kernel.makePlane)).mp hg
  have he := integral_image_eq_integral_abs_det_fderiv_smul
    (volume.prod volume) hm hf h.injOn (f ∘ Kernel.makePlane)
  rw [h.image_eq,Angle.sector,← Measure.prod_restrict] at he
  rw [IntegrableOn,Angle.sector,← Measure.prod_restrict] at hh
  rw [← Kernel.preserves.setIntegral_preimage_emb make_embedding,Measure.volume_eq_prod]
  simp only [Function.comp_apply] at he hh
  rw [he,integral_prod_symm _ hh,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  let g : ℝ → ℝ := fun a => f (point a v)
  have he' : (∫ a in Ioo 0 (π-δ), g a) = (π-δ) * ∫ b, f (eval δ v b) ∂unit := by
    change _ = (π-δ) * ∫ b in Ioo (0:ℝ) 1, g ((π-δ)*b)
    rw [← integral_Icc_eq_integral_Ioo,← integral_Icc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hp.le,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left g hp.ne',mul_one,mul_zero,smul_eq_mul,
      mul_inv_cancel_left₀ hp.ne']
  dsimp only
  rw [show (π-δ)/2 = 1/2 * (π-δ) by ring,mul_assoc,← he',← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro a _
  simp only [make_polar,polar_det (p:=(a,v)) hv,smul_eq_mul,g,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]

end CornerRate.Sector
end Polygon
