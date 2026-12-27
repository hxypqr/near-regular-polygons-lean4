import Polygon.CapacityNormalField

/-! A normal segment from the supporting line to an interior point.
Use a C¹ reflection through the line only along these segments. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter
open scoped Topology NNReal

def normalSegment (d : Plane → ℝ) (v x : Plane) (t : ℝ) : Plane :=
  x + ((t-1)*d x) • v

def normalSlope (U : Plane → ℝ) (d : Plane → ℝ) (v x : Plane) (t : ℝ) : ℝ :=
  fderiv ℝ U (normalSegment d v x t) v

variable {s : Set Plane} {u U d : Plane → ℝ} {v : Plane} {L : ℝ≥0}

lemma segment_derivative (d : Plane → ℝ) (v x : Plane) (t : ℝ) :
    HasDerivAt (normalSegment d v x) (d x • v) t := by
  have h := ((((hasDerivAt_id' t).sub_const 1).mul_const (d x)).smul_const v).const_add x
  rw [one_mul] at h
  exact h

theorem NormalField.of_segment
    (hU : ContDiff ℝ 1 U) (hu : EqOn u U s)
    (h₀ : ∀ x ∈ s, U (normalSegment d v x 0) = 0)
    (hb : ∀ x ∈ s, ∀ t ∈ Icc (0:ℝ) 1, |normalSlope U d v x t| ≤ L)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, LipschitzOnWith L (fun x => normalSlope U d v x t) s) :
    NormalField s u d (normalSlope U d v) L where
  integrable := by
    intro x _
    have hc : Continuous (normalSegment d v x) :=
      continuous_iff_continuousAt.mpr (fun t => (segment_derivative d v x t).continuousAt)
    exact (((hU.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const).intervalIntegrable _ _
  bounded := hb
  lip := hl
  primitive := by
    intro x hx
    have hc : Continuous (normalSegment d v x) :=
      continuous_iff_continuousAt.mpr (fun t => (segment_derivative d v x t).continuousAt)
    refine ⟨U ∘ normalSegment d v x,h₀ x hx,?_,(hU.continuous.comp hc).continuousOn,?_⟩
    · simpa [normalSegment] using (hu hx).symm
    intro t _
    have hh := (hU.differentiable (by simp) (normalSegment d v x t)).hasFDerivAt.comp_hasDerivAt t
      (segment_derivative d v x t)
    rw [map_smul,smul_eq_mul] at hh
    exact hh

end Polygon.Capacity.Dirichlet
