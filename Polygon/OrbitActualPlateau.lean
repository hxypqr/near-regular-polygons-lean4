import Polygon.OrbitWordParamConeJetCompact

/-! A compactly supported simultaneous extension of a family of smooth germs. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Planar
open Real Filter Topology Set Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K U : Set E}

theorem compact_plateau (hk : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1 := by
  rcases K.eq_empty_or_nonempty with hK|hK
  · exact ⟨fun _ => 0,contDiff_const,by simp [HasCompactSupport,tsupport,Function.support],
      by simp [tsupport,Function.support],by simp [hK]⟩
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball (0:E)
  let S := U ∩ ball (0:E) r
  have hs : K ⊆ S := Set.subset_inter hu hr
  obtain ⟨g,hg,hc,hb⟩ := (ho.inter isOpen_ball).exists_contDiff_support_eq (n:=⊤)
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hK hc.continuous.continuousOn
  have hp : 0 < g x := lt_of_le_of_ne (hb (mem_range_self x)).1
    (Ne.symm (show g x ≠ 0 from (show x ∈ Function.support g by rw [hg];exact hs hx)))
  let f := fun y => smoothTransition (3*g y/g x-1)
  have hf : ContDiff ℝ ∞ f :=
    smoothTransition.contDiff.comp (((contDiff_const.mul hc).div_const _).sub contDiff_const)
  have hsub : tsupport f ⊆ S := by
    intro y hy
    have hl : g x / 3 ≤ g y := by
      have h' : tsupport f ⊆ {z | g x / 3 ≤ g z} := by
        apply closure_minimal _ (isClosed_le continuous_const hc.continuous)
        intro z hz
        change g x / 3 ≤ g z
        by_contra! he
        exact hz (smoothTransition.zero_of_nonpos (by
          rw [sub_nonpos,div_le_iff₀ hp]
          linarith))
      exact h' hy
    rw [←show Function.support g = S from hg]
    exact (show 0 < g y from (by linarith)).ne'
  have hcp : HasCompactSupport f := (isCompact_closedBall (0:E) r).of_isClosed_subset
    (isClosed_tsupport _) (fun y hy => ball_subset_closedBall (hsub hy).2)
  refine ⟨f,hf,hcp,fun _ hy => (hsub hy).1,?_⟩
  intro z hz
  have he : g x ≤ g z := hmin hz
  filter_upwards [(hc.continuous.tendsto z).eventually
    (eventually_gt_nhds (show 2*g x/3 < g z by linarith))] with y hy
  exact smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith)

theorem compact_germs {ι : Type} (hk : IsCompact K) (g : ι → E → ℂ)
    (hg : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (g i) y) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧
      ∀ i, ContDiff ℝ ∞ (fun y => (f y:ℂ) * g i y) := by
  let U := {x : E | ∀ i, ContDiffAt ℝ ∞ (g i) x}
  obtain ⟨f,hf,hk',hu,h⟩ := compact_plateau hk (isOpen_interior (s:=U))
    (fun x hx => mem_interior_iff_mem_nhds.mpr (hg x hx))
  refine ⟨f,hf,hk',h,fun i => contDiff_iff_contDiffAt.mpr ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (Complex.ofRealCLM.contDiff.comp hf).contDiffAt.mul (interior_subset (hu hx) i)
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
  rw [image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_mul]

end Polygon.Transfer.NormalForm.Cone.Planar
