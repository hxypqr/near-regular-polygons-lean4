import Polygon.OrbitSpatialCoherentSmooth
import Polygon.OrbitWordParamAngular

/-! # L² normalized packets at spatial scale √h inside the angular clearance tube -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open scoped ContDiff
namespace Profile
variable (G : Profile) {h : ℝ}

def dilate (hh : 0 < h) : Profile where
  g z := (↑((√h)⁻¹) : ℂ) * G.g ((√h)⁻¹ • z)
  measurable := measurable_const.mul (G.measurable.comp (by fun_prop : Measurable (fun z : Plane => (√h)⁻¹ • z)))
  bounded := by
    obtain ⟨M,hM⟩ := G.bounded
    refine ⟨‖(↑((√h)⁻¹) : ℂ)‖ * M,fun z => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  finite := by
    simp only [norm_mul,mul_pow]
    exact ((integrable_comp_smul_iff volume (fun z => ‖G.g z‖^2)
      (inv_ne_zero (Real.sqrt_pos.mpr hh).ne')).mpr G.finite).const_mul _
  mass := by
    simp only [norm_mul,mul_pow,integral_const_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun z => ‖G.g z‖^2)
      (√h)⁻¹ (hR:=by positivity),G.mass]
    simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,mul_one]
    exact mul_inv_cancel₀ (by positivity)

lemma dilate_smooth (hh : 0 < h) (hg : ContDiff ℝ ∞ G.g) :
    ContDiff ℝ ∞ (G.dilate hh).g :=
  contDiff_const.mul (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => (√h)⁻¹ • z)))

theorem dilate_support (hh : 0 < h) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    {z : Plane} (hz : (G.dilate hh).g z ≠ 0) : ‖z‖ < √h := by
  have hn : G.g ((√h)⁻¹ • z) ≠ 0 := fun he => hz (by simp [dilate,he])
  have ht := Metric.mem_ball.mp (hg hn)
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (√h)⁻¹),
    inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hh),mul_one] at ht
  exact ht

end Profile

theorem clearance (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), √h ≤ r*h^(angleExponent m)/512 := by
  have hd : 0 < 1/2-angleExponent m := by
    unfold angleExponent
    rw [sub_sub_cancel]
    positivity
  have hl : Tendsto (fun h : ℝ => h ^ (1/2-angleExponent m)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hd.ne'] using
      ((Real.continuous_rpow_const (q:=1/2-angleExponent m) hd.le).continuousWithinAt
        (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < r/512)),
    self_mem_nhdsWithin] with h h₁ hh
  change 0 < h at hh
  rw [Real.rpow_sub hh,div_lt_iff₀ (by positivity : 0 < h^angleExponent m)] at h₁
  rw [Real.sqrt_eq_rpow]
  linarith

end Polygon.Transfer.NormalForm.Sectors.Coherent
