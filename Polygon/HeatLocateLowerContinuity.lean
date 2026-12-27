import Polygon.CornerRateSteiner
import Polygon.Sandwich

/-! Continuity of the two lower heat coefficients from support-number bounds. -/
noncomputable section
namespace Polygon.HeatSample
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion CornerRate
variable {P : ℕ → Body} {K : Body}

namespace Lower

lemma support_diff (A B : Body) (θ : ℝ) :
    support A.pts θ - support B.pts θ ≤ hausdorffDist A.pts B.pts := by
  apply le_of_forall_gt
  intro ε hε
  obtain ⟨x,hx,he,_⟩ := support_max A.compact A.nonempty θ
  obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx hε
    (hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.compact.isBounded B.compact.isBounded)
  have hf : face θ (x-y) ≤ dist x y := by
    rw [dist_eq_norm]
    exact le_of_sq_le_sq (by linarith only [frame_norm θ (x-y),sq_nonneg (tangent θ (x-y))])
      (norm_nonneg _)
  rw [map_sub,he] at hf
  exact (sub_le_sub_left ((support_max B.compact B.nonempty θ).choose_spec.2.2 y hy)
    _).trans_lt (hf.trans_lt hd)

lemma cross_diff {X : Set Plane} (hX : Figure X) (A B : Body) :
    |crossArea X A.pts - crossArea X B.pts| ≤ hausdorffDist A.pts B.pts *
      hX.areaMeasure.ν.real univ := by
  let D := hX.areaMeasure
  haveI := D.finite
  rw [← D.formula _ (figure_body A),← D.formula _ (figure_body B),
    surfaceIntegral,surfaceIntegral,← integral_sub ((figure_body A).integrable_support _)
      ((figure_body B).integrable_support _),← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le
    (integrable_const (μ:=D.ν) (hausdorffDist A.pts B.pts))
    (Eventually.of_forall fun θ => show ‖support A.pts θ - support B.pts θ‖ ≤ _ by
      rw [Real.norm_eq_abs,abs_sub_le_iff]
      exact ⟨support_diff A B θ,by rw [hausdorffDist_comm]; exact support_diff B A θ⟩)
  rw [integral_const,smul_eq_mul,mul_comm] at h
  exact h

end Lower
open Lower

theorem area_perimeter_limit (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0)) :
    Tendsto (fun i => area (P i)) atTop (𝓝 (area K)) ∧
    Tendsto (fun i => perimeter (P i)) atTop (𝓝 (perimeter K)) := by
  have hc {X : Set Plane} (hx : Figure X) :
      Tendsto (fun i => crossArea X (P i).pts) atTop (𝓝 (crossArea X K.pts)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := h.mul_const (hx.areaMeasure.ν.real univ)
    rw [zero_mul] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => cross_diff hx (P i) K) ht
  have hp := hc disk_figure
  have he (A : Body) : crossArea unitDisk A.pts = perimeter A :=
    (crossArea_comm _ _).trans (disk_perimeter A)
  simp only [he] at hp
  refine ⟨?_,hp⟩
  have hd := h.mul hp
  rw [zero_mul] at hd
  have ht : Tendsto (fun i => crossArea (P i).pts (P i).pts - crossArea K.pts (P i).pts)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hd
    intro i
    rw [Real.norm_eq_abs,crossArea_comm K.pts]
    have hb := cross_diff (figure_body (P i)) (P i) K
    rwa [show (figure_body (P i)).areaMeasure.ν.real univ = perimeter (P i)
      from planar_measure.total (P i)] at hb
  have hl := (ht.add (hc (figure_body K))).div_const 2
  simp only [sub_add_cancel,zero_add,crossArea_self (figure_body K),
    fun i => crossArea_self (figure_body (P i)),mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hl
  exact hl

end Polygon.HeatSample

