import Polygon.OrbitSpatialCoherentGain
import Polygon.OrbitSpatialCoherentReserve
import Polygon.OrbitHexWaveSommerfeldMovingProfile

/-! Rapid decay of every envelope jet beyond any positive multiple of the angular window. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


open Tail
lemma jet_gain {b γ q : ℝ} {d : ℕ} (hb : 0 < b)
    (hh : 0 < h) (hu : h ≤ 1) (hd : q ≤ γ * d)
    (he : b ≤ h^γ * ‖η‖) {M w : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hm : ‖η‖^d * w ≤ M) : w ≤ M / b^d * h^q := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  calc
    _ ≤ (h^γ*‖η‖)^d * w :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le he d) hw
    _ ≤ (h^γ)^d * M := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast hh.le,mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu hd) hM

lemma angular_far (m : ℕ) {b : ℝ} (hh : 0 < h)
    (he : b*h^angleExponent m ≤ √h*‖η‖) :
    b ≤ h^(1/2-angleExponent m)*‖η‖ := by
  rw [Real.rpow_sub hh,←Real.sqrt_eq_rpow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact he

theorem envelope_tail (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ))
    (m k l : ℕ) {b : ℝ} (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R, ∀ η : Plane,
      b*h^angleExponent m ≤ √h*‖η‖ →
      ‖η‖^l * ‖iteratedFDeriv ℝ k (a.envelope hr g) η‖ ≤ M*h^q := by
  have hp : 0 < 1/2-angleExponent m := by
    have he := reserve_pos m
    unfold reserve at he
    linarith
  obtain ⟨d,_,hd⟩ := sufficient_order hp 0 q
  rw [add_zero] at hd
  obtain ⟨M,hM,hm⟩ := envelope_bound hr R g (d+l) k
  refine ⟨M / b^d,by positivity,fun h hh a η he =>
    jet_gain hb hh.1 hh.2 hd (angular_far m hh.1 he) hM.le (by positivity) ?_⟩
  rw [←mul_assoc,←pow_add]
  exact hm a η

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

