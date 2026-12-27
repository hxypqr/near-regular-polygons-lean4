import Polygon.OrbitWordParamConePlanarStrip

/-! # Desingularization of the planar front by the square root delay -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab

open Panel CornerRate.Angle.Sommerfeld
variable (W : Slab)

def planeProfile (z : X) (s : ℝ) : ℂ :=
  -deriv (W.planarPacket z) (z.1+s^2) * ↑(2/(π*√(2*z.1+s^2)) : ℝ)

lemma planeProfile_smooth {z : X × ℝ} (hz : 0 < z.1.1) :
    ContDiffAt ℝ ∞ (Function.uncurry W.planeProfile) z := by
  have hf := partial_smooth (W.packet_smooth.contDiffAt (x:=(z.1,z.1.1+z.2^2)))
  have hg := hf.comp (f:=fun v : X × ℝ => (v.1,v.1.1+v.2^2)) z (by fun_prop)
  have h₁ : 0 < 2*z.1.1+z.2^2 := by positivity
  have h₂ : ContDiffAt ℝ ∞ (fun v : X × ℝ => 2/(π*√(2*v.1.1+v.2^2))) z :=
    ContDiffAt.div contDiffAt_const (contDiffAt_const.mul
      (ContDiffAt.sqrt (by fun_prop) h₁.ne')) (mul_pos pi_pos (sqrt_pos.mpr h₁)).ne'
  exact hg.neg.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z h₂)

lemma plane_unclip {z : X} (hz : 0 < z.1) :
    W.planeAmplitude z.1 z.2 =
    ∫ t in Ioc z.1 (z.1+W.hi), -deriv (W.planarPacket z) t * (direct z.1 t : ℂ) := by
  rw [planeAmplitude,planar,Sector.Test.action,← integral_indicator (show MeasurableSet
      (W.test 1 z.2 z.1).span from measurableSet_Ioc),←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  simp_rw [packet_weight]
  have he : (W.test 1 z.2 z.1).span = Ioc W.lo W.hi := rfl
  simp only [he,indicator_apply,geometricWave,launch]
  by_cases hv : t ∈ Ioc W.lo W.hi
  · by_cases hl : z.1 < t
    · have hh : t ∈ Ioc z.1 (z.1+W.hi) := ⟨hl,by linarith [hv.2]⟩
      simp [hv,hh,mem_Ioi.mpr hl]
    have hh : t ∉ Ioc z.1 (z.1+W.hi) := fun ht => hl ht.1
    simp [hv,hh,hl]
  simp [hv]

lemma plane_integral {z : X} (hz : 0 < z.1) :
    W.planeAmplitude z.1 z.2 = ∫ s in Ioc (0:ℝ) (√W.hi), W.planeProfile z s := by
  let F := fun s : ℝ => z.1+s^2
  let A := Ioc (0:ℝ) (√W.hi)
  have hi := W.pos.le.trans W.ordered
  have him : F '' A = Ioc z.1 (z.1+W.hi) := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      have h := pow_le_pow_left₀ hs.1.le hs.2 2
      rw [sq_sqrt hi] at h
      exact ⟨lt_add_of_pos_right _ (sq_pos_of_pos hs.1),add_le_add_right h _⟩
    intro ht
    have h := sub_pos.mpr ht.1
    refine ⟨√(t-z.1),⟨sqrt_pos.mpr h,sqrt_le_sqrt (by linarith [ht.2])⟩,?_⟩
    unfold F
    rw [sq_sqrt h.le,add_sub_cancel]
  have hinj : InjOn F A := by
    intro u hu v hv he
    exact (sq_eq_sq₀ hu.1.le hv.1.le).mp (add_left_cancel he)
  have hf (v : ℝ) (_ : v ∈ A) : HasDerivWithinAt F (2*v) A v := by
    simpa [F] using (((hasDerivAt_id' v).pow 2).const_add z.1).hasDerivWithinAt (s:=A)
  rw [plane_unclip W hz,← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hf hinj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  have hp := hv.1
  have hc : (F v)^2-z.1^2 = v^2*(2*z.1+v^2) := by unfold F;ring
  dsimp only [planeProfile,direct]
  rw [hc,Real.sqrt_mul (sq_nonneg v),sqrt_sq hp.le,abs_of_pos (by positivity : 0 < 2*v),
    Complex.real_smul]
  change ↑(2*v) * (-deriv (W.planarPacket z) (F v) * ↑((1:ℝ)/(π*(v*√(2*z.1+v^2))))) =
    -deriv (W.planarPacket z) (F v) * ↑((2:ℝ)/(π*√(2*z.1+v^2)))
  rw [mul_left_comm,← Complex.ofReal_mul]
  congr 2
  field_simp

theorem planeAmplitude_smooth {z : X} (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ (Function.uncurry W.planeAmplitude) z := by
  let U := {q : X | 0 < q.1}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hf : ∀ v ∈ U ×ˢ Icc (0:ℝ) (√W.hi),
      ContDiffAt ℝ ∞ (Function.uncurry W.planeProfile) v :=
    fun _ hv => W.planeProfile_smooth hv.1
  exact ((smooth_integral ho hf).congr (f₁:=Function.uncurry W.planeAmplitude)
    (fun _ hq => W.plane_integral hq)).contDiffAt (ho.mem_nhds hz)

end Slab


end Polygon.Transfer.NormalForm.Cone
