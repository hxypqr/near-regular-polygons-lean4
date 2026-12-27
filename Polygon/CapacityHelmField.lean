import Polygon.CapacityHelmMode
import Polygon.CapacityHelmGradient
import Polygon.CapacityHelmStrip

/-! Factorization of an arbitrary bounded eigenmode in a uniform
boundary strip. Its quotient by signed distance has a bounded
Lipschitz norm, including at a multiple eigenvalue. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set Capacity.Dirichlet
open scoped ContDiff NNReal RealInnerProductSpace

variable {K : Body} {x v : Plane} {ρ M : ℝ} {L : ℝ≥0} {f : Plane → ℝ}

def fieldCost (L : ℝ≥0) (M ρ : ℝ) : ℝ≥0 :=
  max (L+L) (Lift.modulus (L+L) M (ρ/4) * 2)

lemma Wall.reflects (W : Wall K x v ρ) (H : Mode K f L M) :
    ∃ (F : Plane → ℝ) (Λ : ℝ), LipschitzWith (L+L) F ∧ Equation (ball x ρ) F Λ ∧
      0 ≤ Λ ∧ Λ ≤ M ∧ EqOn f F K.pts ∧
      ∀ p, offset v x p = 0 → F p = 0 := by
  let e := wallEquiv x W.unit
  obtain ⟨z,Λ,hz,hw,he,hΛ,hM⟩ := H.data
  have hl : LipschitzWith L (f ∘ e) := by
    simpa using H.lip.comp e.isometry.lipschitz
  refine ⟨fun p => f p - f (e p),Λ,H.lip.sub hl,
    reflection hz hw H.lip.continuous he e (mirror_involutive W.unit x) (mirror_center v x)
      W.fixed,hΛ,hM,?_,?_⟩
  · intro p hp
    have hu : e p ∉ interior K.pts := by
      intro hp'
      have hs := support_strict W.unit W.supports hp'
      have h := mirror_offset W.unit x p
      change ⟪v,mirror v x p⟫ < ⟪v,x⟫ at hs
      unfold offset at h
      linarith [W.supports p hp]
    change f p = f p - f (e p)
    rw [H.zero _ hu,sub_zero]
  intro p hp
  change f p - f (mirror v x p) = 0
  simp [mirror,hp]

theorem Wall.factor (W : Wall K x v ρ) (hρ : 0 < ρ) (H : Mode K f L M) :
    ∃ V, NormalField (strip K x ρ) f (offset v x) V (fieldCost L M ρ) := by
  obtain ⟨F,Λ,hF,he,hΛ,hM,hf,hz⟩ := W.reflects H
  let U := Lift.mollify F Λ (ρ/4)
  have hr : 0 < ρ/4 := by positivity
  have hs {p : Plane} (hp : p ∈ ball x (ρ/2)) : U p = F p := by
    apply Lift.mollify_eq hr hΛ hF.continuous he
    intro y hy
    rw [mem_ball]
    linarith [mem_closedBall.mp hy,mem_ball.mp hp,dist_triangle y p x]
  refine ⟨normalSlope U (offset v x) v, NormalField.of_segment
    ((Lift.mollify_smooth hr hF.continuous Λ).of_le (by simp)) ?_ ?_ ?_ ?_⟩
  · intro p hp
    exact (hf (interior_subset hp.1)).trans (hs (ball_subset_ball (by linarith : ρ/8 ≤ ρ/2) hp.2)).symm
  · intro p hp
    rw [hs (ball_subset_ball (by linarith : ρ/4 ≤ ρ/2) (W.segment hp
      (left_mem_Icc.mpr zero_le_one)))]
    apply hz
    simpa [normalSegment,wallPoint,neg_smul,sub_eq_add_neg] using wallPoint_offset W.unit x p
  · intro p hp t ht
    let q := normalSegment (offset v x) v p t
    have heq : U =ᶠ[𝓝 q] F := by
      filter_upwards [isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith : ρ/4 ≤ ρ/2) (W.segment hp ht))] with y hy
      exact hs hy
    change |fderiv ℝ U q v| ≤ _
    rw [← Real.norm_eq_abs,heq.fderiv_eq]
    apply le_trans ((fderiv ℝ F q).le_opNorm v)
    rw [W.unit,mul_one]
    exact (norm_fderiv_le_of_lipschitz ℝ hF).trans
      (by exact_mod_cast (show L+L ≤ fieldCost L M ρ from le_max_left _ _))
  intro t ht
  exact ((Lift.derivative_lip hr hM hF W.unit).comp (W.segment_lip ht)).lipschitzOnWith.weaken
    (le_max_right _ _)

end Polygon.Strict.Helm
