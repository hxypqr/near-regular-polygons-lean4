import Polygon.OrbitHexWaveEnergy

/-! Exponential tests and localization of a weighted L² estimate.
A scalar weight separating two sets is enough to force exact vanishing. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Capacity.Dirichlet Set
open scoped RealInnerProductSpace ContDiff

variable {φ : Plane → ℝ} {a : ℝ}

def weight (φ : Plane → ℝ) (a : ℝ) (x : Plane) := Real.exp (a*φ x) - 1

lemma weight_eq (φ : Plane → ℝ) (a : ℝ) (x : Plane) :
    1 + weight φ a x = Real.exp (a*φ x) := by unfold weight;ring

lemma weight_smooth (hφ : Trials.Smooth φ) (a : ℝ) : Trials.Smooth (weight φ a) where
  cd := (contDiff_const.mul hφ.cd).exp.sub contDiff_const
  cp := hφ.cp.comp_left (g:=fun t => Real.exp (a*t)-1) (by simp)

lemma weight_deriv (hφ : Trials.Smooth φ) (h : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1)
    (ha : 0 ≤ a) (x : Plane) :
    ‖fderiv ℝ (weight φ a) x‖ ≤ a * (1+weight φ a x) := by
  have hd := ((((hφ.cd.differentiable (by simp) x).hasFDerivAt).const_mul a).exp).sub_const 1
  rw [weight_eq,show fderiv ℝ (weight φ a) x = _ from hd.fderiv,norm_smul,norm_smul,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [mul_comm a (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha (h x)) (Real.exp_pos _).le

lemma mass_weight (B : Multiplier (weight φ a)) (v : Sca) :
    mass B v = ∫ x, Real.exp (a*φ x) * (v x)^2 := by
  rw [mass,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae B v] with x hx
  rw [hx,weight_eq,Real.inner_apply]
  ring

lemma weighted_integrable (B : Multiplier (weight φ a)) (v : Sca) :
    Integrable (fun x => Real.exp (a*φ x) * (v x)^2) := by
  refine (L2.integrable_inner (𝕜:=ℝ) v (value B v)).congr ?_
  filter_upwards [value_ae B v] with x hx
  rw [hx,weight_eq,Real.inner_apply]
  ring

end Polygon.Hexagon.Packet.Energy
