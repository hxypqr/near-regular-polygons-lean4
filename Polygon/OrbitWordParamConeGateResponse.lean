import Polygon.OrbitWordParamConeGateTest

/-! # Exact arrival-delay factorization of a diffracted Fourier window -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

open CornerRate.Angle.Sommerfeld

lemma emitted_blend (w ψ r s t : ℝ) :
    (emitted w ψ r s t : ℂ) =
      (√(r*s))⁻¹ • blend (fun v => sample ((w,ψ),(r,s),v)) t := by
  rw [emitted,blend_eq,Complex.ofReal_re,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  ring

namespace Slab
variable {W : Slab}

def lag (W : Slab) (w ψ r s h p T : ℝ) :=
  ∫ t in (W.test h p T).span, (W.test h p T).weight t *
    (diffractiveWave w ψ r s t : ℂ)

theorem Captures.lag_eq (H : W.Captures (r+s)) (w ψ h p T : ℝ) :
    W.lag w ψ r s h p T =
      Hexagon.Packet.phase (p/h*(r+s-T)) * ((√(r*s))⁻¹ • H.gate.moving (w,ψ) r s h p) := by
  let f (t : ℝ) := (W.test h p T).weight t * (emitted w ψ r s (t-(r+s)) : ℂ)
  have he (t : ℝ) : (W.test h p T).weight t * (diffractiveWave w ψ r s t : ℂ) =
      (Ioi (r+s)).indicator f t := by
    by_cases hx : r+s < t <;> simp [f,diffractiveWave,launch,hx]
  have hg : Ioc W.lo W.hi ∩ Ioi (r+s) = Ioc (r+s) W.hi := by
    ext t
    exact ⟨fun ht => ⟨ht.2,ht.1.2⟩, fun ht => ⟨⟨H.low.trans ht.1,ht.2⟩,ht.1⟩⟩
  have ht := intervalIntegral.integral_comp_add_left (a:=0) (b:=W.hi-(r+s)) f (r+s)
  rw [add_zero,add_sub_cancel] at ht
  unfold lag
  simp_rw [he]
  change (∫ t in Ioc W.lo W.hi, (Ioi (r+s)).indicator f t) = _
  rw [setIntegral_indicator measurableSet_Ioi,hg,← intervalIntegral.integral_of_le H.high.le,← ht,
    Gate.moving,Front.response,smul_neg,intervalIntegral.integral_of_le H.gate.pos.le,
    intervalIntegral.integral_of_le (sub_pos.mpr H.high).le]

  rw [← integral_smul,← integral_neg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold f
  rw [H.weight h p T t,add_sub_cancel_left,emitted_blend,← smul_mul_assoc]
  ring

end Slab

end Polygon.Transfer.NormalForm.Cone
