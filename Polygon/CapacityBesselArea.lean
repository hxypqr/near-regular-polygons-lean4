import Polygon.CapacityBesselIntegrable
import Polygon.CapacityFrameVolume

/-! Planar area in a sector of arbitrary orientation. We use the
measure-preserving frame of the side analysis followed by the ordinary
polar Jacobian on the strip of angles contained in (0,π). -/

noncomputable section
namespace Polygon.Capacity.Bessel.Chart
open Set Real Strict Filter MeasureTheory Metric OrbitMark

variable (S : Chart)

def axes (q : ℝ × ℝ) : Plane := S.vertex + q.1 • ray S.β + q.2 • tangent S.β

lemma axes_volume :
    MeasurePreserving S.axes (volume.prod volume) volume ∧ MeasurableEmbedding S.axes := by
  have ht : Side.turn (-tangent S.β) = ray S.β := by
    ext i
    fin_cases i <;> simp [Side.turn,ray,tangent,axis]
  have hv : ‖-tangent S.β‖ = 1 := by
    rw [norm_neg]
    have h : ‖tangent S.β‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      simp [tangent,axis]
    nlinarith [norm_nonneg (tangent S.β)]
  have he : S.axes = Side.frame (S.vertex + Side.edge • ray S.β) (-tangent S.β) := by
    funext q
    rw [axes,Side.frame,ht]
    module
  rw [he]
  exact Side.frame_volume _ hv

lemma polar_point (p : ℝ × ℝ) :
    S.axes (polarCoord.symm p) = S.vertex + p.1 • ray (S.β + p.2) := by
  simp only [axes,polarCoord_symm_apply,ray,tangent,cos_add,sin_add]
  module

def rect (b : ℝ) := Ioo 0 b ×ˢ Ioo 0 (π/S.ν)

def cut (b : ℝ) := S.axes '' (polarCoord.symm '' S.rect b)

lemma polar_inj (b : ℝ) : InjOn polarCoord.symm (S.rect b) := by
  apply polarCoord.symm.injOn.mono
  rw [OpenPartialHomeomorph.symm_source,polarCoord_target]
  intro p hp
  exact ⟨hp.1.1,lt_trans (neg_lt_zero.mpr pi_pos) hp.2.1,
    hp.2.2.trans_le (div_le_self pi_pos.le S.low)⟩

lemma cut_measurable (b : ℝ) : MeasurableSet (S.cut b) :=
  S.axes_volume.2.measurableSet_image'
    ((measurableSet_Ioo.prod measurableSet_Ioo).image_of_continuousOn_injOn
      continuous_polarCoord_symm.continuousOn (S.polar_inj b))

lemma cut_subset {b : ℝ} (hb : b ≤ S.ρ) :
    S.cut b ⊆ S.closedSector ∩ ball S.vertex b := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  rw [S.polar_point]
  have hν := zero_lt_one.trans_le S.low
  constructor
  · refine ⟨(p.1/S.ρ,S.ν*p.2), ⟨⟨div_nonneg hp.1.1.le S.radius_pos.le,
      (div_le_one S.radius_pos).mpr (hp.1.2.le.trans hb)⟩,
      ⟨(mul_pos hν hp.2.1).le,by rw [mul_comm]; exact ((lt_div_iff₀ hν).mp hp.2.2).le⟩⟩,?_⟩
    change S.point (p.1/S.ρ) (S.ν*p.2) = _
    rw [point, angle, mul_div_cancel₀ _ S.radius_pos.ne',mul_div_cancel_left₀ _ hν.ne']
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,ray_unit,mul_one,Real.norm_of_nonneg hp.1.1.le]
    exact hp.1.2

lemma area_formula (b : ℝ) (f : Plane → ℝ) :
    (∫ p in S.cut b, ‖fderiv ℝ f p‖^2) =
      ∫ p in S.rect b, S.energy f p.1 p.2 ∂(volume.prod volume) := by
  have hm : MeasurableSet (S.rect b) := measurableSet_Ioo.prod measurableSet_Ioo
  have he := S.axes_volume
  rw [cut,← he.1.setIntegral_preimage_emb he.2,preimage_image_eq _ he.2.injective]
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume) hm
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) (S.polar_inj b)]
  apply setIntegral_congr_fun hm
  intro p hp
  dsimp only
  rw [det_fderivPolarCoordSymm,abs_of_pos hp.1.1,smul_eq_mul,S.polar_point]
  rfl

end Polygon.Capacity.Bessel.Chart
