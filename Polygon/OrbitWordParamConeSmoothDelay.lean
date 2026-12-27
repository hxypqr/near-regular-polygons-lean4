import Polygon.OrbitWordParamConeMoving

/-! # Smooth extension of the angular pulse over all nonnegative delays -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Hexagon.Packet.Front
variable {u : Angle}

lemma kernel_positive {x : Angle × ℝ} (hw : 0 < x.1.1) (hx : 0 < x.2) :
    ContDiffAt ℝ ∞ (Function.uncurry kernel) x := by
  have hk : 0 < κ x.1 := div_pos hw pi_pos
  have h₀ : 1 < 1+x.2 := by linarith
  have he : (1+x.2)^2-1 ≠ 0 := by nlinarith
  have hl : 1+x.2+√((1+x.2)^2-1) ≠ 0 := by positivity
  have hκ : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => κ z.1) x := by unfold κ;fun_prop
  have ha : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => A z.1) x :=
    contDiffAt_const.div (by fun_prop) hw.ne'
  have hb : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => B z.1) x :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hw.ne'
  let H := fun z : Angle × ℝ => cosh (arcosh (1+z.2)/κ z.1)
  have hg : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => arcosh (1+z.2)) x := by
    unfold arcosh
    exact ContDiffAt.log (ContDiffAt.add (by fun_prop)
      (ContDiffAt.sqrt (by fun_prop) he)) hl
  have hH : ContDiffAt ℝ ∞ H x := (hg.div hκ hk.ne').cosh
  have ht : 1 < H x := one_lt_cosh.mpr
    (div_ne_zero (mt (arcosh_eq_zero_iff h₀.le).mp h₀.ne') hk.ne')
  have hn (a : ℝ) : H x-cos a ≠ 0 := (sub_pos.mpr ((cos_le_one a).trans_lt ht)).ne'
  have h₁ : ContDiffAt ℝ ∞ (fun z : Angle × ℝ => √(2+z.2)) x :=
    ContDiffAt.sqrt (by fun_prop) (by positivity)
  exact (contDiffAt_const.mul ((((ha.add hb).sin.div
    (hH.sub (ha.add hb).cos) (hn _)).add ((ha.sub hb).sin.div
    (hH.sub (ha.sub hb).cos) (hn _))).div h₁ (by positivity))).div
    ((contDiffAt_const.mul hκ).mul contDiffAt_const) (by positivity)

theorem Legal.full (hu : Legal u) :
    ∃ F : Angle × ℝ → ℝ, ∀ᶠ θ in 𝓝 u, ∀ q : ℝ, 0 ≤ q →
      ContDiffAt ℝ ∞ F (θ,q) ∧ F (θ,q) = kernel θ q := by
  obtain ⟨G,hG,he⟩ := hu.extension
  let F := fun z : Angle × ℝ => if 0 ≤ z.2 then kernel z.1 z.2 else G z
  have hg : F =ᶠ[𝓝 (u,0)] G := by
    filter_upwards [he] with z hz
    unfold F
    split
    · exact (hz ‹_›).symm
    · rfl
  have ho : AnalyticAt ℝ F (u,0) := hG.congr hg.symm
  have hm : Tendsto (fun θ : Angle => (θ,(0:ℝ))) (𝓝 u) (𝓝 (u,0)) :=
    (show Continuous (fun θ : Angle => (θ,(0:ℝ))) by fun_prop).tendsto u
  refine ⟨F,?_⟩
  filter_upwards [hu.near,hm.eventually ho.eventually_analyticAt] with θ hθ hc q hq
  refine ⟨?_,if_pos hq⟩
  rcases hq.eq_or_lt with rfl|hpos
  · exact hc.contDiffAt
  apply (kernel_positive (x:=(θ,q)) hθ.positive hpos).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (eventually_gt_nhds hpos)] with z hz
  exact if_pos hz.le


end Polygon.Transfer.NormalForm.Cone
