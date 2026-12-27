import Polygon.BridgeGroundWall
import Polygon.CapacityHelmReflection

/-! # A simultaneous smooth extension at every non-extreme point

For any planar convex body, the global exterior continuation is the
local odd reflection in a neighborhood of each open side. -/

noncomputable section
namespace Polygon
namespace Strict.Helm
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

variable {K : Body} {z : Pair} {Λ : ℝ} {f : Plane → ℝ}

lemma continuous_zero (hz : z ∈ H0 K) (hf : Continuous f) (he : ⇑z.1 =ᵐ[volume] f) :
    ∀ p ∉ interior K.pts, f p = 0 := by
  have hv : EqOn f (fun _ => 0) K.ptsᶜ := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ K.compact.isClosed.isOpen_compl
      hf.continuousOn continuousOn_const
    apply (ae_restrict_iff' K.compact.measurableSet.compl).mpr
    filter_upwards [he,vanish hz] with p hp hz hy
    exact hp.symm.trans (hz (fun h => hy (interior_subset h)))
  intro p hp
  exact hv.closure hf continuous_const (by rw [closure_compl]; exact hp)

theorem prolong_smooth (hz : z ∈ H0 K) (hw : Weak K z Λ) (hf : Continuous f)
    (he : ⇑z.1 =ᵐ[volume] f) (hΛ : 0 ≤ Λ) {x : Plane} (hx : x ∈ K.pts)
    (hn : x ∉ K.pts.extremePoints ℝ) : ContDiffAt ℝ ∞ (prolong K f) x := by
  by_cases hi : x ∈ interior K.pts
  · apply (weak_smooth hz hw hf he hΛ hi).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hi] with p hp
    exact prolong_equal K f (interior_subset hp)
  obtain ⟨e,r,hr,hi',hx',hb,ho⟩ := wall_patch (continuous_zero hz hf he) hx hn hi
  have h := reflection hz hw hf he e hi' hx' hb
  exact (h.smooth (hf.sub (hf.comp e.continuous)) hΛ isOpen_ball
    (mem_ball_self hr)).congr_of_eventuallyEq ho

theorem extend (hz : z ∈ H0 K) (hw : Weak K z Λ) (hf : Continuous f)
    (he : ⇑z.1 =ᵐ[volume] f) (hΛ : 0 ≤ Λ) :
    ∃ g : Plane → ℝ, EqOn g f K.pts ∧
      ∀ x ∈ K.pts, x ∉ K.pts.extremePoints ℝ → ContDiffAt ℝ ∞ g x :=
  ⟨prolong K f,prolong_equal K f,fun _ hx hn => prolong_smooth hz hw hf he hΛ hx hn⟩

end Strict.Helm
end Polygon
