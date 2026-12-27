import Polygon.OrbitHexWaveRadialBarrier
import Polygon.OrbitHexWaveSeparation

/-! Sharp speed one for the true Dirichlet cosine propagator on an
arbitrary body. A hole in the data shrinks at speed at most one. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Metric Set Spectral
open scoped ContDiff

variable {K : Body} {v : Mass K} {c : Plane} {R : ℝ}

theorem inside {t r : ℝ} (hr : 0 < r) (h : r+|t| < R)
    (hv : ∀ᵐ x ∂volume, dist x c < R → v.val x = 0) :
    ∀ᵐ x ∂volume, dist x c < r → (propagate K t v).val x = 0 := by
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
  have he : ∀ᵐ x ∂volume, 0 < φ x → v.val x = 0 := by
    filter_upwards [hv] with x hx hp
    apply hx
    exact lt_of_not_ge (fun hn => hp.ne' (hz x hn))
  filter_upwards [separated hφ hd he t] with x hx hu
  apply hx
  have hm := radial_le c x hε
  have hl := primitive_lower b (s:=radial c ε x)
    (dist_nonneg.trans (le_radial _ _ _)) (by change _ ≤ R-ε;linarith [abs_nonneg t])
  exact lt_of_lt_of_le (by change 0+|t| < R-ε-radial c ε x;linarith) hl

theorem finite_speed (t : ℝ) (hv : ∀ᵐ x ∂volume, dist x c < R → v.val x = 0) :
    ∀ᵐ x ∂volume, dist x c + |t| < R → (propagate K t v).val x = 0 := by
  have he : ∀ᵐ x ∂volume, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ)+|t| < R →
      dist x c < (q:ℝ) → (propagate K t v).val x = 0 := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q:ℝ) ∧ (q:ℝ)+|t| < R
    · filter_upwards [inside hq.1 hq.2 hv] with x hx _ _ using hx
    · exact Eventually.of_forall fun _ h₁ h₂ => (hq ⟨h₁,h₂⟩).elim
  filter_upwards [he] with x hx h
  obtain ⟨q,hq,hu⟩ := exists_rat_btwn (show dist x c < R-|t| by linarith)
  exact hx q (dist_nonneg.trans_lt hq) (by linarith) hq

end Polygon.Hexagon.Packet.Energy
