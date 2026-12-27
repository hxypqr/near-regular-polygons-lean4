import Polygon.OrbitWordParamConeOffSheets

/-! # Spatial neighborhoods independent of the final time cutoff -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable {x : Rays}

theorem uniform_away (hu : Legal x.1) (hr : 0 < x.2.1) (hs : 0 < x.2.2)
    (h : Avoids x T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U ∈ 𝓝 x, ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^j * ‖W.lagged z h p t‖ ≤ C := by
  obtain ⟨S,ρ,hρ,hg⟩ := h.gap hu.positive hr hs
  obtain ⟨F,hF⟩ := hu.full
  obtain ⟨r,hR,hv⟩ := Metric.mem_nhds_iff.mp
    (hg.and ((continuous_fst.tendsto x).eventually hF))
  let U := Metric.closedBall x (r/2)
  have hm (z) (hz : z ∈ U) := hv (Metric.closedBall_subset_ball (half_lt_self hR) hz)
  refine ⟨ρ,hρ,U,Metric.closedBall_mem_nhds _ (half_pos hR),fun W hl hh j => ?_⟩
  have hf (z) (hz : z ∈ U) : W.Separated S (T-ρ) z := by
    refine ⟨(hm z hz).1.1,fun i hi => ?_⟩
    obtain ⟨hi,hd⟩ := (hm z hz).1.2.2.2.2 i hi
    refine ⟨hi,?_⟩
    rcases lt_abs.mp hd with hh' | hh'
    · right; linarith
    · left; linarith
  let V := U ∩ {z : Rays | z.2.1+z.2.2 ≤ T-ρ}
  have hV : IsCompact V := (isCompact_closedBall ..).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hG : ∀ z ∈ (V ×ˢ Icc (0:ℝ) 1) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry (smoothPulse F)) z := by
    intro z hz
    obtain ⟨⟨_,hr,hs,_⟩,he⟩ := hm _ hz.1.1.1
    have ht : z.1.1.2.1 + z.1.1.2.2 ≤ T-ρ := hz.1.1.2
    exact smooth_pulse hr hs ((ht.trans_lt hl).trans_le hz.2.1) hz.1.2.1 (fun q hq => (he q hq).1)
  obtain ⟨C,hC,hc⟩ := separated_rapid S hl j
  obtain ⟨B,hB,hb⟩ := W.blended_rapid hV hG j
  refine ⟨C+B,by positivity,fun z hz u p t => ?_⟩
  obtain ⟨⟨hw,hr,hs,ht,_⟩,he⟩ := hm z hz
  have h₀ := hc _ (hf z hz) u p t
  have hspl : W.lagged z u p t = W.reflected z u p t +
      W.lag z.1.1 z.1.2 z.2.1 z.2.2 u p t :=
    (W.test u p t).action_retarded hw hr hs _
  rcases lt_abs.mp ht with hlate | hearly
  · rw [lagged,Sector.Test.action_retarded _ hw hr hs,
      CornerRate.Angle.Sommerfeld.diffractiveWave,
      action_later (W.test u p t) (D:=z.2.1+z.2.2) (show W.hi ≤ _ by linarith),add_zero]
    exact h₀.trans (le_add_of_nonneg_right hB)
  have ht' : z.2.1 + z.2.2 ≤ T-ρ := by linarith
  rw [hspl,W.lag_against (F:=F) hr hs (ht'.trans_lt hl) (fun q hq => (he q hq).2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [mul_add]
  exact add_le_add h₀ (hb _ ⟨hz,ht'⟩ u p t)

end Slab
end Polygon.Transfer.NormalForm.Cone
