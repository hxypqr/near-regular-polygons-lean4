import Polygon.SharpTruncateGap
import Polygon.SharpTruncateExpose
import Polygon.SharpTruncateSector

/-! # Realizing small cuts with a linear lower bound modulo rigid motions -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set
variable {n : ℕ} [NeZero n] {P : Body} {W V : Fin n → Plane} {B : Fin n → ℝ} {R : ℝ}

theorem linear_cuts (M : Corner.Model P W B V R) (i : Fin n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ K : Body,
      Cut P K (V i) h ∧ b*h ≤ gap P K := by
  obtain ⟨w,a,ha,he⟩ := expose M i
  obtain ⟨b,hb,hb'⟩ := gap_factor w (by positivity : 0 < a/2)
  have hv : V i ∈ P.pts.extremePoints ℝ := by
    rw [M.region_eq]
    exact M.frame.extreme i
  obtain ⟨z,hz⟩ := P.inside
  have hn : V i ≠ z := fun h => Set.disjoint_left.mp (disjoint_interior_extremePoints _)
    (h.symm ▸ hz) hv
  have hp := norm_sub_pos_iff.mpr hn
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with h hh
  change h < ‖V i-z‖ at hh
  let d := ⟪w,V i⟫ - a*h
  let A := {x : Plane | ⟪w,x⟫ ≤ d}
  have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hconv : Convex ℝ A := convex_halfSpace_le (Contact.dot w).isLinear d
  have hz' : z ∈ interior A := by
    have hl := (mul_lt_mul_of_pos_left hh ha).trans_le (he _ (interior_subset hz))
    rw [inner_sub_right] at hl
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun x => ⟪w,x⟫) z := by fun_prop
    exact (hc.eventually (eventually_lt_nhds (show ⟪w,z⟫ < d by unfold d; linarith))).mono
      fun _ h' => h'.le
  let K : Body := ⟨P.pts ∩ A,P.compact.inter_right hA,P.convex.inter hconv,
    ⟨z,by rw [interior_inter]; exact ⟨hz,hz'⟩⟩⟩
  have hK : K.pts ⊆ P.pts := inter_subset_left
  refine ⟨K,⟨hK,?_⟩,hb' _ _ _ hK ?_⟩
  · intro x hx ho
    have hn' : d < ⟪w,x⟫ := lt_of_not_ge fun h' => ho ⟨interior_subset hx,h'⟩
    have hu := he x (interior_subset hx)
    rw [inner_sub_right] at hu
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    apply le_of_mul_le_mul_left _ ha
    unfold d at hn'
    linarith
  intro u hu
  obtain ⟨x,hx,y,hy,heq,_⟩ := span_achieved K u
  have hw : a*h ≤ ⟪w,V i - x⟫ := by
    have hx' : ⟪w,x⟫ ≤ ⟪w,V i⟫ - a*h := hx.2
    rw [inner_sub_right]
    linarith
  have h₁ := (real_inner_le_norm (w-u) (V i-x)).trans
    (mul_le_mul_of_nonneg_right (show ‖w-u‖ ≤ a/2 by
      rw [← dist_eq_norm,dist_comm]; exact mem_closedBall.mp hu) (norm_nonneg _))
  rw [inner_sub_left] at h₁
  have h₂ : a/2*h ≤ ⟪u,V i - x⟫ := by linarith only [h₁,he x (hK hx),hw]
  have h₃ := span_le hv.1 (hK hy) u
  rw [heq]
  rw [inner_sub_right] at h₂ h₃ ⊢
  linarith

end Polygon.Sharp.Truncate
