import Polygon.OrbitHexWaveRadialBarrier

/-! Compact smooth barriers with unit gradient and sharp interior margin. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Metric Set
open scoped ContDiff

namespace Patch

theorem shell (c : Plane) {t r R : ℝ} (hr : 0 < r) (h : r+|t| < R) :
    ∃ φ : Plane → ℝ, Trials.Smooth φ ∧ (∀ x, ‖fderiv ℝ φ x‖ ≤ 1) ∧
      (∀ x, R ≤ dist x c → φ x = 0) ∧ (∀ x, dist x c ≤ r → |t| < φ x) := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (show (0:ℝ) < (R-r-|t|)/2 by linarith)
  let b : ContDiffBump (0:ℝ) := ⟨R-ε,R,by linarith [abs_nonneg t],by linarith⟩
  let φ := primitive b ∘ radial c ε
  have hz (x : Plane) (hx : R ≤ dist x c) : φ x = 0 :=
    primitive_zero b (hx.trans (le_radial c x ε))
  have hφ : Trials.Smooth φ :=
    ⟨(primitive_smooth b).comp (radial_smooth c hε),
      HasCompactSupport.intro (isCompact_closedBall c R) (fun x hx =>
        hz _ (le_of_not_gt (fun h => hx (mem_closedBall.mpr h.le))))⟩
  have hd (x : Plane) : ‖fderiv ℝ φ x‖ ≤ 1 := by
    have hu := (primitive_deriv b (radial c ε x)).comp_hasFDerivAt x
      ((radial_smooth c hε).differentiable (by simp) x).hasFDerivAt
    rw [show fderiv ℝ φ x = _ from hu.fderiv,norm_smul,norm_neg,
      Real.norm_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_right b.nonneg (radial_deriv c ε x)).trans b.le_one
  refine ⟨φ,hφ,hd,hz,?_⟩
  intro x hu
  have hm := radial_le c x hε
  have hl := primitive_lower b (s:=radial c ε x)
    (dist_nonneg.trans (le_radial _ _ _)) (by change _ ≤ R-ε;linarith [abs_nonneg t])
  exact lt_of_lt_of_le (by change |t| < R-ε-radial c ε x;linarith) hl

end Patch
end Polygon.Hexagon.Packet.Energy
