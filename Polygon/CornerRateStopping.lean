import Polygon.CornerRateFirstPassage

/-! Equality of both endpoint distributions restricted to hitting paths. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential

attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

lemma cell_ae (hs : ∀ᵐ ω ∂L.μ, B.W ω startTime = 0)
    (θ t : ℝ) (ht : 0 < t) : B.cell θ t startTime endpoint =ᵐ[L.μ] B.hits θ t := by
  filter_upwards [hs] with ω hw
  apply propext
  constructor
  · rintro ⟨⟨u,_,hu⟩,_⟩
    exact ⟨u,hu⟩
  rintro ⟨u,hu⟩
  refine ⟨⟨u,u.property.2,hu⟩,?_⟩
  rintro ⟨v,hv,hf⟩
  have he : v = startTime := le_antisymm hv v.property.1
  rw [he,hw,map_zero] at hf
  exact ht.not_ge hf

theorem CellSymmetry.reflection (P : B.CellSymmetry) (G : B.GaussianPath)
    (hs : ∀ᵐ ω ∂L.μ, B.W ω startTime = 0) : B.Reflection where
  start := hs
  terminal := G.terminal
  independent := G.independent
  reflected θ t ht S hS := by
    haveI := L.prob
    let H := B.hits θ t
    let X := B.last θ
    let Y := fun ω => 2*t - X ω
    have hx : Measurable X := B.measurable_last θ
    have hy : Measurable Y := measurable_const.sub hx
    have hc (U : Set Ω) : L.μ (U ∩ H) = L.μ (B.cell θ t startTime endpoint ∩ U) := by
      rw [inter_comm]
      apply measure_congr
      filter_upwards [cell_ae hs θ t ht] with ω hω
      exact congrArg (fun p => p ∧ ω ∈ U) hω.symm
    have he : (L.μ.restrict H).map X = (L.μ.restrict H).map Y := by
      refine Measure.ext_of_Iic _ _ fun r => ?_
      rw [Measure.map_apply hx measurableSet_Iic,Measure.map_apply hy measurableSet_Iic,
        Measure.restrict_apply (hx measurableSet_Iic),Measure.restrict_apply (hy measurableSet_Iic),
        hc,hc]
      refine le_antisymm (P.cdf_le θ t ht id isometry_id r) ?_
      have hi : Isometry (fun x : ℝ => 2*t - x) := by
        apply Isometry.of_dist_eq
        intro x y
        rw [Real.dist_eq,Real.dist_eq,show 2*t-x-(2*t-y) = -(x-y) by ring,abs_neg]
      have h := P.cdf_le θ t ht _ hi r
      simp only [sub_sub_cancel] at h
      exact h
    have h := DFunLike.congr_fun he S
    rw [Measure.map_apply hx hS,Measure.map_apply hy hS,
      Measure.restrict_apply (hx hS),Measure.restrict_apply (hy hS),inter_comm _ H,
      inter_comm _ H] at h
    exact h

end Polygon.CornerRate.Motion
