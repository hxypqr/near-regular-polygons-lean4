import Polygon.Angles

/-!
# Passage from finite normal sets to the limiting angle law

At each stage a direction belongs to a labelled gap, whose probability
is proportional to its length. The maximal gap is bounded away from π.
Almost sure convergence of these lengths suffices for both limit
formulas, even if the limiting support has positive arclength.
-/

noncomputable section
namespace Polygon.Angles
open MeasureTheory Real Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma ratio_mem {D d : ℝ} (hD : D < π) (hd : d ∈ Icc 0 D) :
    ratio d ∈ Ici 1 := by
  have hp : 0 < 1 - d/π :=
    sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (hd.2.trans_lt hD))
  exact (one_le_inv₀ hp).mpr (sub_le_self _ (div_nonneg hd.1 Real.pi_pos.le))

lemma continuousOn_ratio {D : ℝ} (hD : D < π) : ContinuousOn ratio (Icc 0 D) := by
  unfold ratio
  refine (continuousOn_const.sub (continuousOn_id.div_const π)).inv₀ ?_
  intro d hd
  exact (sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (hd.2.trans_lt hD))).ne'

private lemma finite_integral {m : ℕ} {g : Ω → Fin m} (hg : Measurable g) (f : Fin m → ℝ) :
    (∫ ω, f (g ω) ∂μ) = ∑ j, μ.real (g ⁻¹' {j}) * f j := by
  classical
  have hs (j : Fin m) : MeasurableSet (g ⁻¹' {j}) := hg (measurableSet_singleton _)
  let u := fun j => (g ⁻¹' {j}).indicator (fun _ => f j)
  have he (ω : Ω) : f (g ω) = ∑ j, u j ω := by
    simp [u, Set.indicator, Finset.sum_ite_eq]
  have hi : ∀ j ∈ (Finset.univ : Finset (Fin m)), Integrable (u j) μ :=
    fun j _ => (integrable_const _).indicator (hs j)
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j _ => integral_indicator_const (f j) (hs j)

variable {m : ℕ → ℕ} {δ : ∀ i, Fin (m i) → ℝ} {g : ∀ i, Ω → Fin (m i)}
    {D : ℝ} {Δ : Ω → ℝ}

/-- Continuous statistics of the gap length converge under the uniform
direction law. The finite alphabets may change at every step. -/
theorem weighted_convergence (hg : ∀ i, Measurable (g i))
    (hw : ∀ i j, μ.real (g i ⁻¹' {j}) = δ i j/(2*π))
    (hd : ∀ i j, δ i j ∈ Icc 0 D)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => δ i (g i ω)) atTop (𝓝 (Δ ω)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 D)) :
    Tendsto (fun i => ∑ j, δ i j/(2*π) * f (δ i j)) atTop
      (𝓝 (∫ ω, f (Δ ω) ∂μ)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hf.norm
  have hmeas (i : ℕ) : AEStronglyMeasurable (fun ω => f (δ i (g i ω))) μ :=
    ((measurable_of_finite (fun j => f (δ i j))).comp (hg i)).aestronglyMeasurable
  have hbd (i : ℕ) : ∀ᵐ ω ∂μ, ‖f (δ i (g i ω))‖ ≤ C :=
    Eventually.of_forall fun ω => hC ⟨_, hd i (g i ω),rfl⟩
  have hlim' : ∀ᵐ ω ∂μ, Tendsto (fun i => f (δ i (g i ω))) atTop (𝓝 (f (Δ ω))) := by
    filter_upwards [hlim] with ω hω
    have h : ∀ᶠ i in atTop, δ i (g i ω) ∈ Icc 0 D :=
      Eventually.of_forall fun i => hd i (g i ω)
    exact (hf _ (isClosed_Icc.mem_of_tendsto hω h)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hω,h⟩)
  have ht := tendsto_integral_of_dominated_convergence (fun _ => C) hmeas
    (integrable_const C) hbd hlim'
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [finite_integral (hg i) (fun j => f (δ i j))]
  simp only [hw]

/-- The two polygon formulas pass to the limit. In the first sum the
corner angle is α = π − δ and the angle ratio is π/α. -/
theorem limit_formulas (hg : ∀ i, Measurable (g i))
    (hw : ∀ i j, μ.real (g i ⁻¹' {j}) = δ i j/(2*π))
    (hD : D < π) (hd : ∀ i j, 0 < δ i j ∧ δ i j ≤ D)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => δ i (g i ω)) atTop (𝓝 (Δ ω)))
    {B W : ℝ}
    (hbridge : Tendsto (fun i =>
      2*π * ∑ j, (ratio (δ i j) - 1/ratio (δ i j))/24) atTop (𝓝 B))
    (hdisk : Tendsto (fun i => ∑ j, Real.tan (δ i j/2)) atTop (𝓝 W)) :
    (∀ᵐ ω ∂μ, 1 ≤ ratio (Δ ω)) ∧
    B = (2*π/12) * (∫ ω, ratio (Δ ω) + 1 ∂μ) ∧
    W = 2 * (∫ ω, G (ratio (Δ ω)) ∂μ) := by
  have hd' : ∀ i j, δ i j ∈ Icc 0 D := fun i j => ⟨(hd i j).1.le,(hd i j).2⟩
  have hr := continuousOn_ratio hD
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hlim] with ω hω
    exact ratio_mem hD (isClosed_Icc.mem_of_tendsto hω
      (Eventually.of_forall fun i => hd' i (g i ω)))
  · have hf : ContinuousOn (fun d => ratio d + 1) (Icc 0 D) := hr.add continuousOn_const
    have ht := (weighted_convergence hg hw hd' hlim hf).const_mul (2*π/12)
    apply tendsto_nhds_unique hbridge
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [gap_heat ((hd i j).2.trans_lt hD)]
    ring
  · have hf : ContinuousOn (fun d => G (ratio d)) (Icc 0 D) :=
      continuousOn_G.comp hr (fun _ hx => ratio_mem hD hx)
    have ht := (weighted_convergence hg hw hd' hlim hf).const_mul 2
    apply tendsto_nhds_unique hdisk
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, gap_disk (hd i j).1 ((hd i j).2.trans_lt hD)]

/-- Rigidity from approximation by finite normal sets. The strong
conclusion is expressed directly in the original gap lengths. -/
theorem rigidity_from_finite {n : ℕ} (hn : 3 ≤ n)
    (hg : ∀ i, Measurable (g i))
    (hw : ∀ i j, μ.real (g i ⁻¹' {j}) = δ i j/(2*π))
    (hD : D < π) (hd : ∀ i j, 0 < δ i j ∧ δ i j ≤ D)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => δ i (g i ω)) atTop (𝓝 (Δ ω)))
    {A L V W B : ℝ}
    (hbridge : Tendsto (fun i =>
      2*π * ∑ j, (ratio (δ i j) - 1/ratio (δ i j))/24) atTop (𝓝 B))
    (hdisk : Tendsto (fun i => ∑ j, Real.tan (δ i j/2)) atTop (𝓝 W))
    (hheat : 2*π * ((target n+1)/12) ≤ B)
    (hA : 0 < A) (hmixed : A*W ≤ V^2) (hper : 2*V = L)
    (hiso : L^2 / (4*A) = (n:ℝ) * Real.tan (π/n)) :
    W = (n:ℝ) * Real.tan (π/n) ∧ V^2 = A*W ∧
    B = 2*π * ((target n+1)/12) ∧ Δ =ᵐ[μ] (fun _ => 2*π/n) := by
  obtain ⟨hx,hb,hd'⟩ := limit_formulas hg hw hD hd hlim hbridge hdisk
  obtain ⟨hw',hv,hb',he⟩ := limit_rigidity (X:=fun ω => ratio (Δ ω)) hn hx
    hb hheat hd' hA hmixed hper hiso
  exact ⟨hw',hv,hb',he.mono fun _ hx' => gap_of_target hn hx'⟩

end Polygon.Angles
