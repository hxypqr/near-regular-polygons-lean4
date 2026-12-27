import Polygon.OrbitSpatialWaveTubeCalculus

/-! # A fixed radial taper and its differential bounds -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


def unitTaper : ContDiffBump (0:Plane) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def taper (p : Plane) : ℂ := unitTaper p

lemma taper_smooth : ContDiff ℝ ∞ taper :=
  Complex.ofRealCLM.contDiff.comp unitTaper.contDiff

lemma taper_central {p : Plane} (hp : ‖p‖ < 1/4) :
    taper p = 1 ∧ fderiv ℝ taper p = 0 ∧ fderiv ℝ (fderiv ℝ taper) p = 0 := by
  have h : taper =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_lt_nhds hp)] with x hx
    have he : x ∈ closedBall (0:Plane) unitTaper.rIn := by
      rw [mem_closedBall,dist_zero_right]
      exact hx.le
    rw [taper,unitTaper.one_of_mem_closedBall he,Complex.ofReal_one]
  exact ⟨h.eq_of_nhds,spatial_locally_constant h⟩

lemma taper_out {p : Plane} (hp : 1/2 < ‖p‖) :
    taper p = 0 ∧ fderiv ℝ taper p = 0 ∧ fderiv ℝ (fderiv ℝ taper) p = 0 := by
  have h : taper =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hp)] with x hx
    have he : unitTaper.rOut ≤ dist x 0 := by
      rw [dist_zero_right]
      exact hx.le
    rw [taper,unitTaper.zero_of_le_dist he,Complex.ofReal_zero]
  exact ⟨h.eq_of_nhds,spatial_locally_constant h⟩

lemma taper_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ taper x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ taper) x‖ ≤ C := by
  have h : ContDiff ℝ ∞ (fderiv ℝ taper) := taper_smooth.fderiv_right (by simp)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn
    (h.continuous_fderiv (by simp)).continuousOn
  have hn : 0 ≤ |A|+|B| := by positivity
  refine ⟨_,hn,fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0:Plane) 1
  · exact ⟨(hA _ hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
      (hB _ hx).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  obtain ⟨_,he,hf⟩ := taper_out (show 1/2 < ‖x‖ by linarith)
  have aux {E : Type} [NormedAddCommGroup E] (u : E) (hu : u = 0) : ‖u‖ ≤ |A| + |B| := by
    rw [hu,norm_zero]; exact hn
  refine ⟨aux _ he,ContinuousLinearMap.opNorm_le_bound _ hn ?_⟩
  intro p
  rw [hf,zero_apply,norm_zero]
  exact mul_nonneg hn (norm_nonneg _)

def scaledPoint (x ξ : Plane) (r t : ℝ) (p : Plane) :=
  r⁻¹ • (p - center x ξ t)

lemma scaledPoint_norm {r : ℝ} (hr : 0 < r) (x ξ p : Plane) (t : ℝ) :
    ‖scaledPoint x ξ r t p‖ = dist p (center x ξ t)/r := by
  rw [scaledPoint,norm_smul,Real.norm_of_nonneg (by positivity),dist_eq_norm,div_eq_inv_mul]

lemma scaledPoint_joint (x ξ : Plane) (r : ℝ) :
    Continuous (Function.uncurry (scaledPoint x ξ r)) := by
  unfold Function.uncurry scaledPoint center
  fun_prop

lemma scaledPoint_time (x ξ p : Plane) (r t : ℝ) :
    HasDerivAt (fun s => scaledPoint x ξ r s p) (r⁻¹ • (-velocity ξ)) t := by
  simpa only [one_smul] using!
    ((((hasDerivAt_id' t).smul_const (velocity ξ)).const_add x).const_sub p).const_smul r⁻¹


end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

