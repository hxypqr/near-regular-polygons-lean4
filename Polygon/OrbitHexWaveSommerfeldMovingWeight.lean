import Polygon.OrbitHexWaveSommerfeldMovingRotate

/-! An integrable tail estimate valid in all terminal orientations. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


open Tail

lemma two_jets {w C D : ℝ} (hw : 0 ≤ w) (hC : w ≤ C)
    (hD : ‖η‖^4*w ≤ D) : w ≤ 16*(C+D)*weight η := by
  rw [weight,Real.rpow_neg (by positivity),show (4:ℝ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  rcases le_total ‖η‖ 1 with he|he
  · have hd : 0 ≤ D := (by positivity : 0 ≤ ‖η‖^4*w).trans hD
    have ht : (1+‖η‖)^4 ≤ 16 := le_trans
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖η‖ ≤ 2) 4) (by norm_num)
    exact mul_le_mul ht (hC.trans (le_add_of_nonneg_right hd)) hw (by positivity)
  calc
    _ ≤ (2*‖η‖)^4*w := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hw
    _ = 16*(‖η‖^4*w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hD.trans (le_add_of_nonneg_left (hw.trans hC))) (by positivity)

theorem oriented_tail (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ))
    (m k : ℕ) {b : ℝ} (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R,
      ∀ e : Plane ≃ᵢ Plane, ∀ η : Plane, b*h^angleExponent m ≤ √h*‖η‖ →
      ‖iteratedFDeriv ℝ k (rotate e (a.envelope hr g)) η‖ ≤ M*h^q*weight η := by
  obtain ⟨C,hC,hc⟩ := envelope_tail hr R g m k 0 hb q
  obtain ⟨D,hD,hd⟩ := envelope_tail hr R g m k 4 hb q
  refine ⟨16*(C+D),by positivity,fun h hh a e η he => ?_⟩
  have hp : b*h^angleExponent m ≤ √h*‖e.toRealLinearIsometryEquiv η‖ := by
    rwa [LinearIsometryEquiv.norm_map]
  have hu := hc h hh a _ hp
  rw [pow_zero,one_mul] at hu
  have hv := two_jets (norm_nonneg _) hu (hd h hh a _ hp)
  rw [rotate_jets]
  simpa only [weight,LinearIsometryEquiv.norm_map,add_mul,mul_assoc] using hv

lemma weight_le_one (η : Plane) : weight η ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg η)) (by norm_num)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

