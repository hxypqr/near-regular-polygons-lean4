import Polygon.BridgeEdgeWall
import Polygon.CapacityHelmField

/-! # Simultaneous reflection and regularization of an entire side strip -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Set Filter Topology Metric Real
open Strict.Helm
open scoped ContDiff NNReal RealInnerProductSpace

variable {D : Body} {c v : Plane} {a b ρ d L' : ℝ} {f U : Plane → ℝ} {M : ℝ} {L : ℝ≥0}

structure Panel (f U : Plane → ℝ) (c v : Plane) (a b d L' : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  unit : ‖v‖ = 1
  value : ∀ x ∈ Icc a b, ∀ y ∈ Icc 0 d, U (frame c v (x,y)) = f (frame c v (x,y))
  zero : ∀ x ∈ Icc a b, U (frame c v (x,0)) = 0
  nearby : ∀ x ∈ Icc a b, ∀ y ∈ Ioc 0 d, U =ᶠ[𝓝 (frame c v (x,y))] f
  first : ∀ x ∈ Icc a b, ∀ y ∈ Icc 0 d, ‖fderiv ℝ U (frame c v (x,y))‖ ≤ L'
  second : ∀ w : Plane, ‖w‖ = 1 → ∀ p q : Plane,
    ‖fderiv ℝ U p w - fderiv ℝ U q w‖ ≤ L' * dist p q

def cost (L : ℝ≥0) (M ρ : ℝ) : ℝ :=
  max ((L+L:ℝ≥0) : ℝ) (Lift.modulus (L+L) M (ρ/4) : ℝ)

lemma panel (hw : Flat D c v a b ρ) (hab : a ≤ b) (hρ : 0 < ρ) (hf : Mode D f L M) :
    ∃ U : Plane → ℝ, Panel f U c v a b (ρ/4) (cost L M ρ) := by
  obtain ⟨z,Λ,hz,hz',he,hΛ,hM⟩ := hf.data
  have hv := (hw a (left_mem_Icc.mpr hab)).unit
  let e := wallEquiv c hv
  let F := fun p => f p - f (e p)
  have hl : LipschitzWith L (f ∘ e) := by simpa using hf.lip.comp e.isometry.lipschitz
  have hF : LipschitzWith (L+L) F := hf.lip.sub hl
  have heq (p : Plane) (hp : p ∈ D.pts) : F p = f p := by
    have hs := (hw a (left_mem_Icc.mpr hab)).supports
    simp only [frame_dot hv,sub_zero] at hs
    have ho : e p ∉ interior D.pts := by
      intro hp'
      have h := support_strict hv hs hp'
      change ⟪v,Strict.Helm.mirror v c p⟫ < ⟪v,c⟫ at h
      have h' := mirror_offset hv c p
      unfold Strict.Helm.offset at h'
      linarith [hs p hp]
    exact sub_eq_self.mpr (hf.zero _ ho)
  have hwall (x : ℝ) : wallEquiv (frame c v (x,0)) hv = e := by
    ext p : 1
    change Strict.Helm.mirror v (frame c v (x,0)) p = Strict.Helm.mirror v c p
    simp [Strict.Helm.mirror,Strict.Helm.offset,frame_dot hv]
  have hr : 0 < ρ/4 := by positivity
  let U := Lift.mollify F Λ (ρ/4)
  have hU (x : ℝ) (hx : x ∈ Icc a b) : EqOn U F (ball (frame c v (x,0)) (ρ/2)) := by
    have h' := reflection hz hz' hf.lip.continuous he (wallEquiv (frame c v (x,0)) hv)
      (mirror_involutive hv _) (mirror_center v _) (hw x hx).fixed
    rw [hwall] at h'
    intro p hp
    apply Lift.mollify_eq hr hΛ hF.continuous h'
    intro q hq
    rw [mem_ball]
    linarith [mem_closedBall.mp hq,mem_ball.mp hp,dist_triangle q p (frame c v (x,0))]
  have hd (x y : ℝ) (hy : y ∈ Icc 0 (ρ/4)) :
      frame c v (x,y) ∈ ball (frame c v (x,0)) (ρ/2) := by
    rw [mem_ball,frame_dist hv,sub_zero,abs_of_nonneg hy.1]
    linarith [hy.2]
  have hd' (x y : ℝ) (hy : y ∈ Icc 0 (ρ/4)) :
      frame c v (x,y) ∈ ball (frame c v (x,0)) ρ :=
    ball_subset_ball (half_le_self hρ.le) (hd x y hy)
  refine ⟨U,Lift.mollify_smooth hr hF.continuous Λ,hv,?_,?_,?_,?_,?_⟩
  · intro x hx y hy
    exact (hU x hx (hd _ _ hy)).trans (heq _ ((hw x hx).fills _ (hd' _ _ hy)
      (by rw [frame_dot hv,frame_dot hv,sub_zero]; exact sub_le_self _ hy.1)))
  · intro x hx
    rw [hU x hx (hd x 0 ⟨le_rfl,hr.le⟩)]
    have H : e (frame c v (x,0)) = frame c v (x,0) := by
      rw [← hwall x]; exact mirror_center _ _
    simp [F,H]
  · intro x hx y hy
    have hi := (hw x hx).inside (hd' x _ (Ioc_subset_Icc_self hy))
      (by rw [frame_dot hv,frame_dot hv,sub_zero]; exact sub_lt_self _ hy.1)
    filter_upwards [isOpen_ball.mem_nhds (hd x _ (Ioc_subset_Icc_self hy)),
      isOpen_interior.mem_nhds hi] with p hp hi'
    exact (hU x hx hp).trans (heq _ (interior_subset hi'))
  · intro x hx y hy
    have h' : U =ᶠ[𝓝 (frame c v (x,y))] F :=
      (isOpen_ball.eventually_mem (hd x y hy)).mono fun _ h => hU x hx h
    rw [h'.fderiv_eq]
    exact (norm_fderiv_le_of_lipschitz ℝ hF).trans (le_max_left _ _)
  intro w hw' p q
  rw [← dist_eq_norm_sub]
  exact ((Lift.derivative_lip hr hM hF hw').dist_le_mul p q).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end SideKernel.Edge
end Polygon
