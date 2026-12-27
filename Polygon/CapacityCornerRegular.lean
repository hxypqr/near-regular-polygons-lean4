import Polygon.CapacityCornerFits
import Polygon.CapacityBesselBoundaryInputs

/-! The traces vanish because the continuous zero extension represents
the same Dirichlet vector. Every point strictly between the tip and the
outer arc avoids the extreme points, including points on both sides. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Set Real Filter MeasureTheory Dirichlet
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

variable {K : Body} {S : Bessel.Chart} {f : Plane → ℝ}

structure RegularMode (K : Body) (f : Plane → ℝ) (C : ℝ≥0) : Prop where
  lip : LipschitzOnWith C f K.pts
  regular : ∀ p ∈ K.pts, p ∉ K.pts.extremePoints ℝ → ContDiffAt ℝ 2 f p

lemma Fits.point (H : Fits K S) {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 π) :
    S.point r t ∈ K.pts :=
  H.closed ⟨(r,t),⟨hr,ht⟩,rfl⟩

lemma Fits.not_extreme (H : Fits K S) {r t : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc 0 π) :
    S.point r t ∉ K.pts.extremePoints ℝ := by
  intro he
  have h₀ := H.point (left_mem_Icc.mpr zero_le_one) ht
  have h₁ := H.point (right_mem_Icc.mpr zero_le_one) ht
  have hseg : S.point r t ∈ openSegment ℝ (S.point 0 t) (S.point 1 t) := by
    refine ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,?_⟩
    simp only [Bessel.Chart.point,mul_zero,mul_one,zero_smul,add_zero]
    module
  have h := he.2 h₀ h₁ hseg
  have hh : S.point 0 t = S.point r t := h
  simp only [Bessel.Chart.point,mul_zero,zero_smul,add_zero,left_eq_add] at hh
  have hz := congrArg norm hh
  rw [norm_smul,Bessel.ray_unit,mul_one,norm_zero] at hz
  exact (norm_pos_iff.mpr (mul_pos S.radius_pos hr.1).ne').ne hz.symm

lemma Fits.smoothSides (H : Fits K S) {C : ℝ≥0} (hf : RegularMode K f C)
    (hz : ∀ p ∈ frontier K.pts, f p = 0) : S.SmoothSides f := by
  refine ⟨hf.lip.continuousOn.mono H.closed,?_,fun r hr => hz _ (H.left r hr),
    fun r hr => hz _ (H.right r hr)⟩
  exact fun r hr t ht => hf.regular _ (H.point (Ioo_subset_Icc_self hr) ht)
    (H.not_extreme hr ht)

theorem zero_trace {z : Strict.Pair} (hz : z ∈ Strict.H0 K) (hf : ContinuousOn f K.pts)
    (he : ∀ᵐ p ∂volume, p ∈ interior K.pts → z.1 p = f p) {G : Plane → ℝ}
    (hc : Continuous G) (hG : ∀ᵐ p ∂volume, G p = z.1 p) :
    ∀ p ∈ frontier K.pts, f p = 0 := by
  have hr : EqOn f G (interior K.pts) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_interior
      (hf.mono interior_subset) hc.continuousOn
    apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
    filter_upwards [he,hG] with p hp hq hi
    exact (hp hi).symm.trans hq.symm
  have hu : EqOn f G K.pts := hr.of_subset_closure hf hc.continuousOn interior_subset
    (by rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]; exact subset_closure)
  have ho := K.compact.isClosed.isOpen_compl
  have ha : G =ᵐ[volume.restrict K.ptsᶜ] (fun _ => (0:ℝ)) := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [hG,Strict.vanish hz] with p hp hx hn
    exact hp.trans (hx (fun h => hn (interior_subset h)))
  have h := Measure.eqOn_open_of_ae_eq ha ho hc.continuousOn continuousOn_const
  intro p hp
  exact (hu (K.compact.isClosed.frontier_subset hp)).trans (h.closure hc continuous_const (by rw [closure_compl]; exact hp.2))

theorem ground_trace {A R : Body} {P Q : ℕ → Body} {F : Family A R P Q}
    (M : BoundaryModes F) {G : ℕ → Plane → ℝ} (h : Ground F G) :
    ∀ᶠ k in atTop, ContinuousOn (M.u k 0) (F.outer k).pts →
      ∀ p ∈ frontier (F.outer k).pts, M.u k 0 p = 0 := by
  filter_upwards [h] with k hk hc
  obtain ⟨⟨C,hC⟩,he⟩ := hk
  let W := F.spaces.pair k
  have hw : W.outerMode 0 ∈ W.Q := W.Q.smul_mem _ (W.q_mem _)
  have hh : (inclusion A (W.outerMode 0),(W.outerMode 0).val) ∈ Strict.H0 (F.outer k) := hw
  exact zero_trace hh hc (M.represents k 0) hC.continuous he

end Polygon.Capacity.Corner
