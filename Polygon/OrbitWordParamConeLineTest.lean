import Polygon.OrbitWordParamConeLineFoci

/-! # Arbitrary-order decay along the physical line, with no lower bound input -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {S : Set Foci} {z : Foci} {v : Plane}

lemma left_regular (h : ∀ w ∈ S, ∀ t ∈ Icc (0:ℝ) 1, Good v (slide v w t)) :
    Regular S (leftLeg v) := by
  intro a ha
  change ContDiffAt ℝ ∞ (fun y : Foci × ℝ => dist (translated y.1.1 v y.2) y.1.2.1) a
  simp only [dist_eq_norm]
  exact (show ContDiffAt ℝ ∞ (fun y : Foci × ℝ => translated y.1.1 v y.2 - y.1.2.1) a by
    unfold translated; fun_prop).norm ℝ (sub_ne_zero.mpr (h _ ha.1 _ ha.2).1)

lemma right_regular (h : ∀ w ∈ S, ∀ t ∈ Icc (0:ℝ) 1, Good v (slide v w t)) :
    Regular S (rightLeg v) := by
  intro a ha
  change ContDiffAt ℝ ∞ (fun y : Foci × ℝ => dist (translated y.1.1 v y.2) y.1.2.2.1) a
  simp only [dist_eq_norm]
  exact (show ContDiffAt ℝ ∞ (fun y : Foci × ℝ => translated y.1.1 v y.2 - y.1.2.2.1) a by
    unfold translated; fun_prop).norm ℝ (sub_ne_zero.mpr (h _ ha.1 _ ha.2).2.1)

def lineTest (W V : Slab) (v : Plane) (f : Foci → ℝ → ℂ) (T h : ℝ) (z : Foci) :=
  ∫ t in (0:ℝ)..1, f z t *
    W.planar (dist (translated z.1 v t) z.2.1) h (p₁ z) T *
    V.planar (dist (translated z.1 v t) z.2.2.1) h (p₂ z) T

theorem line_pass (hg : Good v z) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (W V : Slab) (f : Foci → ℝ → ℂ), Regular (Metric.closedBall z d) f →
      (∀ w ∈ Metric.closedBall z d, ∀ t ∈ ({0,1} : Set ℝ), f w =ᶠ[𝓝 t] fun _ => 0) →
      ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ w ∈ Metric.closedBall z d,
        ‖lineTest W V (d • v) f T h w‖ ≤ C*h^k := by
  obtain ⟨d,hd,hg⟩ := hg.window
  refine ⟨d,hd,fun W V f hf h₀ T k => ?_⟩
  refine planar_pass (p:=p₁) (q:=p₂) W V (isCompact_closedBall ..)
    (left_regular hg) (right_regular hg)
    (fun w hw t ht => dist_pos.mpr (hg w hw t ht).1)
    (fun w hw t ht => dist_pos.mpr (hg w hw t ht).2.1)
    (fun _ _ => by unfold p₁;fun_prop) (fun _ _ => by unfold p₂;fun_prop)
    (fun w hw => (hg w hw 0 ⟨le_rfl,zero_le_one⟩).2.2.1)
    (fun w hw => (hg w hw 0 ⟨le_rfl,zero_le_one⟩).2.2.2.1)
    hf h₀ ?_ T k
  intro w hw t ht
  have hh := hg w hw t ht
  rw [leg_slope _ _ _ hh.1 hh.2.1]
  exact hh.2.2.2.2

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
