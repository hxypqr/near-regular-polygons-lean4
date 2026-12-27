import Polygon.OrbitWordParamConeDelayed

/-! # Arbitrary-order estimates on both sides of every strict wavefront -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable {x : Rays}

theorem after_corner (hu : Legal x.1) (hr : 0 < x.2.1) (hs : 0 < x.2.2)
    (ht : x.2.1+x.2.2 < T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∃ U ∈ 𝓝 x, ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^j * ‖W.lagged z h p t‖ ≤ C := by
  have h : Avoids x T := ⟨ht.ne,fun i hi => ((image_short hr hs hi).trans ht).ne⟩
  obtain ⟨ρ,hρ,he⟩ := off_image h hu.positive hr hs
  obtain ⟨F,hF⟩ := hu.full
  let d := min ρ (T-(x.2.1+x.2.2))
  have hd : 0 < d := lt_min hρ (sub_pos.mpr ht)
  have hd₁ : d ≤ ρ := min_le_left ..
  have hd₂ : d ≤ T-(x.2.1+x.2.2) := min_le_right ..
  refine ⟨d,hd,fun W hl hh => ?_⟩
  obtain ⟨U,hU,hu'⟩ := he W (by linarith) (by linarith)
  have h₁ : Continuous (fun z : Rays => z.2.1+z.2.2) := by fun_prop
  have ht' : x.2.1+x.2.2 < W.lo := by linarith
  have hv : ∀ᶠ z in 𝓝 x, 0 < z.1.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ z.2.1+z.2.2 < W.lo ∧
      ∀ q : ℝ, 0 ≤ q → ContDiffAt ℝ ∞ F (z.1,q) ∧ F (z.1,q) = kernel z.1 q := by
    obtain ⟨_,_,_,hg⟩ := h.gap hu.positive hr hs
    filter_upwards [hg,(h₁.tendsto x).eventually (eventually_lt_nhds ht'),
      (continuous_fst.tendsto x).eventually hF] with z hz hh hf
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hh,hf⟩
  obtain ⟨r,hR,hv'⟩ := Metric.mem_nhds_iff.mp hv
  let S := Metric.closedBall x (r/2)
  have hS := Metric.closedBall_mem_nhds x (half_pos hR)
  have hm (z) (hz : z ∈ S) := hv' (Metric.closedBall_subset_ball (half_lt_self hR) hz)
  have hG : ∀ z ∈ (S ×ˢ Icc (0:ℝ) 1) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry (smoothPulse F)) z := by
    intro z hz
    obtain ⟨_,hr,hs,ht,hf⟩ := hm _ hz.1.1
    exact smooth_pulse hr hs (ht.trans_le hz.2.1) hz.1.2.1 (fun q hq => (hf q hq).1)
  refine ⟨U ∩ S,inter_mem hU hS,fun j => ?_⟩
  obtain ⟨C,hC,hc⟩ := hu' j
  obtain ⟨B,hB,hb⟩ := W.blended_rapid (isCompact_closedBall ..) hG j
  refine ⟨C+B,by positivity,fun z hz u p t => ?_⟩
  obtain ⟨hw,hr,hs,ht,hf⟩ := hm z hz.2
  have hspl : W.lagged z u p t = W.reflected z u p t +
      W.lag z.1.1 z.1.2 z.2.1 z.2.2 u p t :=
    (W.test u p t).action_retarded hw hr hs _
  rw [hspl,W.lag_against (F:=F) hr hs ht (fun q hq => (hf q hq).2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [mul_add]
  exact add_le_add (hc _ hz.1 u p t) (hb _ hz.2 u p t)

theorem away (hu : Legal x.1) (hr : 0 < x.2.1) (hs : 0 < x.2.2) (ht : Avoids x T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∃ U ∈ 𝓝 x, ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^j * ‖W.lagged z h p t‖ ≤ C := by
  rcases lt_or_gt_of_ne ht.1 with h|h
  · exact after_corner hu hr hs h
  exact before_corner ht hu.positive hr hs h

end Slab


end Polygon.Transfer.NormalForm.Cone
