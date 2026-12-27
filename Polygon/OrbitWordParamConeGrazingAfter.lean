import Polygon.OrbitWordParamConeGrazingRapid

/-! # Uniform temporal decay beyond the vertex arrival, including grazing rays -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable {x : Rays}

theorem uniform_after (hw : 0 < x.1.1) (hπ : x.1.1 < π) (hr : 0 < x.2.1) (hs : 0 < x.2.2)
    (ht : x.2.1+x.2.2 < T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U ∈ 𝓝 x, ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^j * ‖W.lagged z h p t‖ ≤ C := by
  obtain ⟨L,hL,hT⟩ := exists_between ht
  have hQ : 0 < delayed x L := by
    rw [delayed,Front.offset,add_sub_cancel]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hL (by positivity) (by decide))) (by positivity)
  let χ : ContDiffBump (0:ℝ) := ⟨delayed x L/4,delayed x L/2,by positivity,by linarith⟩
  have hχ : χ.rOut < delayed x L := half_lt_self hQ
  have hc : ContinuousAt (fun z : Rays => delayed z L) x := by
    unfold delayed Front.offset
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  obtain ⟨S,_,hS⟩ := finite_labels x hw
  have h₁ : Continuous (fun z : Rays => z.2.1+z.2.2) := by fun_prop
  have h₂ : Continuous (fun z : Rays => z.1.1) := by fun_prop
  have h₃ : Continuous (fun z : Rays => z.2.1) := by fun_prop
  have h₄ : Continuous (fun z : Rays => z.2.2) := by fun_prop
  have hv : ∀ᶠ z in 𝓝 x, x.1.1/2 < z.1.1 ∧ z.1.1 < π ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧
      z.2.1+z.2.2 < L ∧ χ.rOut < delayed z L ∧ ∀ i, visible z i → i ∈ S := by
    filter_upwards [(h₂.tendsto x).eventually (eventually_gt_nhds (half_lt_self hw)),
      (h₂.tendsto x).eventually (eventually_lt_nhds hπ),
      (h₃.tendsto x).eventually (eventually_gt_nhds hr),
      (h₄.tendsto x).eventually (eventually_gt_nhds hs),
      (h₁.tendsto x).eventually (eventually_lt_nhds hL),
      hc.eventually (eventually_gt_nhds hχ),hS] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  obtain ⟨d,hd,hv'⟩ := Metric.mem_nhds_iff.mp hv
  let U := Metric.closedBall x (d/2)
  have hm (z) (hz : z ∈ U) := hv' (Metric.closedBall_subset_ball (half_lt_self hd) hz)
  refine ⟨T-L,sub_pos.mpr hT,U,Metric.closedBall_mem_nhds x (half_pos hd),fun W hl _ j => ?_⟩
  have hL' : L < W.lo := by linarith
  have hu : ∀ z ∈ U, x.1.1/2 ≤ z.1.1 ∧ z.1.1 ≤ π ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧
      z.2.1+z.2.2 < W.lo ∧ ∀ t ∈ Icc W.lo W.hi, χ.rOut < delayed z t := by
    intro z hz
    obtain ⟨hw,hπ,hr,hs,ht,hχ,_⟩ := hm z hz
    refine ⟨hw.le,hπ.le,hr,hs,ht.trans hL',fun t hy => hχ.trans_le ?_⟩
    have hx := hL'.trans_le hy.1
    have hL₀ : 0 < L := (add_pos hr hs).trans ht
    simp only [delayed,Front.offset,add_sub_cancel]
    gcongr
  obtain ⟨C,hC,hc⟩ := separated_rapid S hL' j
  obtain ⟨D,hD,hf⟩ := Grazing.lag_rapid W χ (isCompact_closedBall ..) (half_pos hw) hu j
  refine ⟨C+D,by positivity,fun z hz u p t => ?_⟩
  obtain ⟨ha,_,hr,hs,ht,_,hv⟩ := hm z hz
  have hw' := (half_pos hw).trans ha
  have hd : W.Separated S L z := ⟨hw',fun i hi =>
    ⟨hv i hi,Or.inl ((image_short hr hs hi).trans ht).le⟩⟩
  have hspl : W.lagged z u p t = W.reflected z u p t +
      W.lag z.1.1 z.1.2 z.2.1 z.2.2 u p t :=
    (W.test u p t).action_retarded hw' hr hs _
  rw [hspl]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [mul_add]
  exact add_le_add (hc z hd u p t) (hf z hz u p t)

end Slab


end Polygon.Transfer.NormalForm.Cone
