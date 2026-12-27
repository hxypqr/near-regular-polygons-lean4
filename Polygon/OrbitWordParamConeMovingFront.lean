import Polygon.OrbitWordParamConeAperture

/-! # Uniform analytic time extension for perturbed openings, rays and radii -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

abbrev Params := Angle × (ℝ × ℝ) × ℝ

def sample (z : Params) (t : ℝ) : ℂ :=
  ↑(kernel z.1 (Front.offset z.2.1.1 z.2.1.2 t * z.2.2))

def tube (u : Angle) (d a b : ℝ) : Set Params :=
  Metric.closedBall u d ×ˢ box a b ×ˢ Set.Icc 0 1

lemma compact_tube (u : Angle) (d a b : ℝ) : IsCompact (tube u d a b) :=
  (isCompact_closedBall _ _).prod ((box_compact a b).prod isCompact_Icc)

variable {u : Angle} {a b : ℝ}

theorem Legal.tube (h : Legal u) (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∃ F : Params → ℝ → ℂ, ∀ z ∈ Cone.tube u d a b, ∀ t ∈ Set.Icc 0 d,
        AnalyticAt ℝ (F z) t ∧ F z t = sample z t ∧
        ContDiffAt ℝ ∞ (Function.uncurry F) (z,t) := by
  obtain ⟨G,hG,he⟩ := h.extension
  let f := fun (w : (Angle × ℝ) × (ℝ × ℝ) × ℝ) =>
    (w.1.1,Front.offset w.2.1.1 w.2.1.2 w.1.2 * w.2.2)
  have hv : ∀ᶠ x in 𝓝 (u,(0:ℝ)), ∀ v ∈ box a b ×ˢ Set.Icc (0:ℝ) 1,
      AnalyticAt ℝ G (f (x,v)) ∧
      (0 ≤ (f (x,v)).2 → G (f (x,v)) = kernel (f (x,v)).1 (f (x,v)).2) := by
    apply ((box_compact a b).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).eventually_forall_of_forall_eventually
    intro v hv
    have hr := ha.trans_le hv.1.1.1
    have hs := ha.trans_le hv.1.2.1
    have hf : ContinuousAt f ((u,0),v) := by
      unfold f Front.offset
      refine ContinuousAt.prodMk ?_ (ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) ?_) <;>
        first | fun_prop | dsimp; positivity
    have hz : f ((u,0),v) = (u,0) := by simp [f,Front.offset]
    have ht : Tendsto f (𝓝 ((u,0),v)) (𝓝 (u,0)) := by simpa only [hz] using hf.tendsto
    exact ht.eventually (hG.eventually_analyticAt.and he)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hv
  let H := fun w : Params × ℝ =>
    (w.1.1,Front.offset w.1.2.1.1 w.1.2.1.2 w.2 * w.1.2.2)
  refine ⟨d/2,half_pos hd,fun z t => Complex.ofRealCLM (G (H (z,t))),fun z hz t ht => ?_⟩
  have hr := ha.trans_le hz.2.1.1.1
  have hs := ha.trans_le hz.2.1.2.1
  have h₀ := ht.1
  have hx : (z.1,t) ∈ Metric.ball (u,(0:ℝ)) d := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Real.norm_of_nonneg h₀]
    exact (max_le (Metric.mem_closedBall.mp hz.1) ht.2).trans_lt (half_lt_self hd)
  obtain ⟨hg,hg'⟩ := hD hx z.2 hz.2
  have hg₀ : AnalyticAt ℝ G (H (z,t)) := hg
  have ho : 0 ≤ Front.offset z.2.1.1 z.2.1.2 t := by
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right h₀) _)
  refine ⟨?_,?_,?_⟩
  · have ht' : AnalyticAt ℝ (Front.offset z.2.1.1 z.2.1.2) t :=
      (((analyticAt_const.add analyticAt_id).pow 2).sub analyticAt_const).div_const
    have hH : AnalyticAt ℝ (fun t => H (z,t)) t :=
      (analyticAt_const (v:=z.1)).prod (ht'.mul (analyticAt_const (v:=z.2.2)))
    exact (Complex.ofRealCLM.analyticAt _).comp (f:=fun t => G (H (z,t)))
      (hg₀.comp (f:=fun t => H (z,t)) hH)
  · exact congrArg Complex.ofReal (hg' (mul_nonneg ho hz.2.2.1))
  · have hH : ContDiffAt ℝ ∞ H (z,t) := by
      unfold H Front.offset
      refine ContDiffAt.prodMk ?_ (ContDiffAt.mul (ContDiffAt.div ?_ ?_ ?_) ?_) <;>
        first | fun_prop | dsimp; positivity
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp (f:=G ∘ H) (z,t)
      (hg₀.contDiffAt.comp (f:=H) _ hH)

end Cone

end Polygon.Transfer.NormalForm
