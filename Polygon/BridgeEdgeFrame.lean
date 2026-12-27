import Polygon.BridgeGroundWeight
import Polygon.CapacityHelmHalfPlane
import Polygon.CapacityClassicalInputs

/-! # A common side frame for the supporting polygon and the enclosed body -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential OrbitMark
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {R : Body} {K : ℕ → Body}

def anchor (i : Fin n) := apothem n • normal n i

lemma frame_foot (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) {x : ℝ} (hx : x ∈ Icc 0 1) :
    frame (anchor i) (normal n i) (x,0) = foot i x := by
  rw [← foot_eq hn hR i hx]
  simp only [frame,anchor,zero_smul,sub_zero,point,offset_eq hx]

theorem compatible (hn : 3 ≤ n) (hR : Regular n R) (h : Approaches K R) :
    ∃ F : Frames n R K, ∀ᶠ k in atTop, (placed R (Q hn hR ∘ K) K k).pts =
      region (fun i => F.v i k) (fun i => ⟪F.v i k,F.c i k⟫) := by
  let p := fun k => marked hn hR (K k)
  have hd : Tendsto (fun k => hausdorffDist (aligned (K k) R).pts R.pts) atTop (𝓝 0) := by
    simp_rw [optimal_dist]
    exact h
  obtain ⟨hw,hz,_,hf⟩ := convergence hn p hd
  have ht : ∀ᶠ k in atTop, 2 * hausdorffDist (aligned (K k) R).pts R.pts < apothem n := by
    have H := hd.const_mul 2
    rw [mul_zero] at H
    exact H.eventually (gt_mem_nhds (geom hn).2.2.2)
  have H (i : Fin n) : ∀ᶠ k in atTop, (p k).z i ∈ (aligned (K k) R).pts ∧
      ‖(p k).w i‖ = 1 ∧ ∀ y ∈ (aligned (K k) R).pts, ⟪(p k).w i,y⟫ ≤ ⟪(p k).w i,(p k).z i⟫ := by
    filter_upwards [ht,hf] with k hk hf'
    obtain ⟨d,he,_⟩ := (p k).near hk i
    exact ⟨hf'.2.2 i,he ▸ d.unit,fun y hy => (p k).contains y hy i⟩
  have ha := (geom hn).2.2.2
  have h₀ : (0 : Plane) ∈ interior R.pts :=
    interior_maximal (ball_subset_closedBall.trans (Contact.inball hn hR))
      isOpen_ball (mem_ball_self ha)
  refine ⟨⟨fun i k => (p k).z i,fun i k => (p k).w i,hz,hw,H,fun i =>
    frames hd (hz i) (hw i) (H i) (normal_interior ha h₀ (regular_span hn hR i))⟩,?_⟩
  filter_upwards [hf] with k hk
  change (align (K k) R) '' (place ((p k).outer hn) (align (K k) R).symm).pts = _
  rw [place_cancel]
  exact hk.2.1

lemma frame_dot {v : Plane} (hv : ‖v‖ = 1) (c : Plane) (x y : ℝ) :
    ⟪v,frame c v (x,y)⟫ = ⟪v,c⟫ - y := by
  simp [frame,inner_add_right,inner_sub_right,real_inner_smul_right,turn_orthogonal,hv]

lemma frame_dist {v : Plane} (hv : ‖v‖ = 1) (c : Plane) (x y t : ℝ) :
    dist (frame c v (x,y)) (frame c v (x,t)) = |y-t| := by
  simp [frame,dist_eq_norm,← sub_smul,norm_smul,hv,abs_sub_comm t y]

omit [NeZero n] in
lemma frame_tendsto (F : Frames n R K) (i : Fin n) {x y : ℕ → ℝ} {a b : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => frame (F.c i k) (F.v i k) (x k,y k)) atTop
      (𝓝 (frame (anchor i) (normal n i) (a,b))) :=
  ((F.center i).add ((hx.sub_const edge).smul ((turn_cont.tendsto _).comp (F.normal i)))).sub
    (hy.smul (F.normal i))

end SideKernel.Edge
end Polygon
