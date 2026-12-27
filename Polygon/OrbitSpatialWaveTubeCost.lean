import Polygon.OrbitSpatialWaveTube
import Polygon.OrbitSpatialWaveTubeTail

/-! # Second-order cutoff loss and support of the error -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r : ℝ}

lemma scaled_jet (x ξ : Plane) (hr : 0 < r) (t : ℝ) (p : Plane) (k : ℕ) :
    r^k * ‖iteratedFDeriv ℝ k ((tube x ξ r hr).a t) p‖ =
      ‖iteratedFDeriv ℝ k taper (scaledPoint x ξ r t p)‖ := by
  have he := Annulus.norm_rescale hr ((tube x ξ r hr).a t)
    (center x ξ t) (scaledPoint x ξ r t p) k
  have hf : (fun y : Plane => (tube x ξ r hr).a t (center x ξ t + r • y)) = taper := by
    funext y
    change taper (r⁻¹ • (center x ξ t + r • y - center x ξ t)) = _
    rw [add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have hp : center x ξ t + r • scaledPoint x ξ r t p = p := by
    rw [scaledPoint,smul_inv_smul₀ hr.ne',add_sub_cancel]
  rw [hf,hp] at he
  exact he.symm

lemma scaled_speed (ξ : Plane) (hr : 0 < r) :
    ‖r⁻¹ • (-velocity ξ)‖ ≤ r⁻¹ := by
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (speed_bound ξ)

theorem tube_cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x ξ : Plane) {r : ℝ} (hr : 0 < r), r ≤ 1 →
      ∀ (t : ℝ) (p : Plane), (tube x ξ r hr).CostAt t p (C / r^2) := by
  obtain ⟨A,hA,ha⟩ := taper_estimate
  refine ⟨2*A,by positivity,?_⟩
  intro x ξ r hr hu t p
  let y := scaledPoint x ξ r t p
  let v := r⁻¹ • (-velocity ξ)
  have hv : ‖v‖ ≤ r⁻¹ := scaled_speed ξ hr
  have hr' : A/r ≤ 2*A/r^2 := by
    field_simp
    linarith [mul_le_of_le_one_right hA hu]
  refine ⟨?_,?_,?_,?_⟩
  · change ‖spatial v (spatial v taper) y‖ ≤ _
    refine (second_bound taper_smooth _ _).trans ((mul_le_mul (ha y).2
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) hA).trans ?_)
    rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · refine (lap_bound (tube_smooth x ξ hr t) p).trans ?_
    rw [le_div_iff₀ (by positivity),mul_comm _ (r^2),mul_left_comm,scaled_jet]
    have he := (ha y).2
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  · change ‖fderiv ℝ taper y v‖ ≤ _
    refine ((fderiv ℝ taper y).le_opNorm _).trans ((mul_le_mul (ha y).1 hv (norm_nonneg _) hA).trans ?_)
    rw [←div_eq_mul_inv]
    exact hr'
  · refine le_trans ?_ hr'
    have e := scaled_jet x ξ hr t p 1
    rw [pow_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at e
    rw [le_div_iff₀ hr,mul_comm,e]
    exact (ha y).1

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

