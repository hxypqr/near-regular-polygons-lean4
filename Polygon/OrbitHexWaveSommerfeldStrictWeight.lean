import Polygon.OrbitWordParamConeRadialWeight
import Polygon.OrbitWordParamConeMoving

/-! The actual angular density of the retarded kernel near a strict ray.
The same neighborhood works for every hyperbolic parameter, including zero. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set Metric CornerRate Hexagon.Packet
open scoped ContDiff

open Polygon.CornerRate.Angle.Sommerfeld

variable {u : Angle}

lemma Legal.denominators (h : Legal u) :
    0 < 1-cos (A u+B u) ∧ 0 < 1-cos (A u-B u) := by
  have hp : (1-cos (A u+B u)) * (1-cos (A u-B u)) ≠ 0 := by
    rw [Front.denominator]
    exact pow_ne_zero _ (sub_ne_zero.mpr h.strict)
  exact ⟨lt_of_le_of_ne (sub_nonneg.mpr (cos_le_one _)) (left_ne_zero_of_mul hp).symm,
    lt_of_le_of_ne (sub_nonneg.mpr (cos_le_one _)) (right_ne_zero_of_mul hp).symm⟩

def density (z : Angle × ℝ) := Sector.Radial.weight z.1.1 z.1.2 z.2

lemma density_eq (z : Angle × ℝ) :
    density z = (-2/z.1.1) * angular (π/z.1.1*z.2) (A z.1) (B z.1) := by
  unfold density Sector.Radial.weight A B
  rw [zero_add,show π/z.1.1*π = π^2/z.1.1 by ring]

theorem Legal.density_smooth (h : Legal u) (t : ℝ) : ContDiffAt ℝ ∞ density (u,t) := by
  have h₀ := h.positive.ne'
  have ha : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => A z.1) (u,t) :=
    contDiffAt_const.div (by fun_prop) h₀
  have hb : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => B z.1) (u,t) :=
    ContDiffAt.div (by fun_prop) (by fun_prop) h₀
  have hc : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => π/z.1.1*z.2) (u,t) :=
    by
      refine ContDiffAt.mul ?_ (by fun_prop)
      exact contDiffAt_const.div (by fun_prop) h₀
  have hd : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => -2/z.1.1) (u,t) :=
    contDiffAt_const.div (by fun_prop) h₀
  have he (x : ℝ) (hx : 0 < 1-cos x) :
      2 * (cosh (π/u.1*t) - cos x) ≠ 0 :=
    (mul_pos (by norm_num) (by linarith [one_le_cosh (π/u.1*t)])).ne'
  rw [show density = _ from funext density_eq]
  exact hd.mul ((((ha.add hb).sin.div
    (contDiffAt_const.mul (hc.cosh.sub (ha.add hb).cos)) (he _ h.denominators.1)).add
    ((ha.sub hb).sin.div (contDiffAt_const.mul (hc.cosh.sub (ha.sub hb).cos))
      (he _ h.denominators.2))).div_const 2)

def densityCap (u : Angle) :=
  |(-2:ℝ)/u.1| * ((1 / (2*(1-cos (A u+B u))) + 1 / (2*(1-cos (A u-B u))))/2)

lemma Legal.density_le (h : Legal u) (t : ℝ) : |density (u,t)| ≤ densityCap u := by
  have he (d x : ℝ) (hx : 0 < 1-cos x) : |sine d x| ≤ 1 / (2*(1-cos x)) := by
    rw [sine,abs_div,abs_of_pos (show 0 < 2*(cosh d-cos x) by linarith [one_le_cosh d])]
    exact div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity) (by linarith [one_le_cosh d])
  rw [density_eq,angular,abs_mul,abs_div _ (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add (he _ _ h.denominators.1) (he _ _ h.denominators.2)))
    (by norm_num)) (abs_nonneg _)

theorem Legal.density_control (h : Legal u) :
    ∃ d M : ℝ, 0 < d ∧ 0 ≤ M ∧ ∀ θ ∈ closedBall u d, ∀ t : ℝ,
      ContDiffAt ℝ ∞ density (θ,t) ∧ |Sector.Radial.weight θ.1 θ.2 t| ≤ M := by
  have ha : ContinuousAt A u := continuousAt_const.div continuousAt_fst h.positive.ne'
  have hb : ContinuousAt B u :=
    (continuousAt_const.mul continuousAt_snd).div continuousAt_fst h.positive.ne'
  have hc : ContinuousAt densityCap u := by
    unfold densityCap
    refine ((continuousAt_const.div continuousAt_fst h.positive.ne').abs).mul
      ((ContinuousAt.add ?_ ?_).div_const _)
    · exact continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.sub (continuous_cos.continuousAt.comp (ha.add hb))))
        (mul_ne_zero two_ne_zero h.denominators.1.ne')
    · exact continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.sub (continuous_cos.continuousAt.comp (ha.sub hb))))
        (mul_ne_zero two_ne_zero h.denominators.2.ne')
  obtain ⟨d,hd,he⟩ := nhds_basis_closedBall.mem_iff.mp
    (h.near.and (hc.eventually (eventually_lt_nhds (lt_add_one (densityCap u)))))
  refine ⟨d,densityCap u+1,hd,?_,fun θ hθ t => ?_⟩
  · exact (abs_nonneg _).trans ((h.density_le 0).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨hh,hM⟩ := he hθ
  exact ⟨hh.density_smooth t,(hh.density_le t).trans hM.le⟩

end Polygon.Transfer.NormalForm.Cone

