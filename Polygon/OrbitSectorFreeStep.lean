import Polygon.OrbitSectorCaloric

/-! # Uniform control of free Gaussian averages along convergent sequences -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {δ B t s : ℝ} {F : ℝ → Plane → ℝ} {x : Plane}

lemma free_scaled {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → Plane → ℝ} {h : ι → ℝ} {y : ι → Plane} {G : Plane → ℝ}
    (hi : ∀ᶠ i in l, 0 < h i) (hc : ∀ᶠ i in l, Continuous (g i))
    (hb : ∀ᶠ i in l, ∀ z, ‖g i z‖ ≤ B)
    (ht : ∀ z, Tendsto (fun i => g i (y i + sqrt (2*h i) • z)) l (𝓝 (G z))) :
    Tendsto (fun i => Kernel.mean (h i) (g i) (y i)) l
      (𝓝 (∫ p, G (Free.V p) ∂standard)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have hl : Tendsto (fun i => ∫ p, g i (y i + sqrt (2*h i) • Free.V p) ∂standard) l
      (𝓝 (∫ p, G (Free.V p) ∂standard)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B) _ _ (integrable_const _)
    · exact Eventually.of_forall fun p => ht (Free.V p)
    · filter_upwards [hc] with i hi'
      exact (hi'.measurable.comp (measurable_const.add
        ((show Measurable (fun _ : Construction.Pair => sqrt (2*h i)) from measurable_const).smul Free.measurable_V))).aestronglyMeasurable
    filter_upwards [hb] with i hi'
    exact Eventually.of_forall fun _ => hi' _
  apply hl.congr'
  filter_upwards [hi,hc] with i hi' hc'
  exact (Free.scale _ hc'.measurable _ hi').symm

lemma free_limit_pos {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → ℝ} {y : ι → Plane} (H : Envelope F)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : 0 < s) (hu : Tendsto u l (𝓝 t))
    (hy : Tendsto y l (𝓝 x)) (he : ∀ᶠ i in l, u i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => Kernel.mean s (F (u i)) (y i)) l (𝓝 (Kernel.mean s (F t) x)) := by
  obtain ⟨B,hB⟩ := H.bound
  have h := Free.scale (F t) (H.spatial ht).measurable x hs
  unfold Kernel.mean
  rw [show (∫ z, gauss s x z * F t z) = _ from h]
  apply free_scaled (g:=fun i => F (u i)) (h:=fun _ => s) (y:=y)
    (G:=fun z => F t (x + sqrt (2*s) • z)) (Eventually.of_forall fun _ => hs)
    (he.mono fun _ hi => H.spatial hi) (he.mono fun _ hi => hB _ hi)
  intro z
  exact (H.cont t ht _).tendsto.comp (hu.prodMk_nhds (hy.add tendsto_const_nhds))

lemma free_limit_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u h : ι → ℝ} {y : ι → Plane} (H : Envelope F)
    (ht : t ∈ Icc (0:ℝ) 1) (hh : Tendsto h l (𝓝 0)) (hi : ∀ᶠ i in l, 0 < h i)
    (hu : Tendsto u l (𝓝 t)) (hy : Tendsto y l (𝓝 x))
    (he : ∀ᶠ i in l, u i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => Kernel.mean (h i) (F (u i)) (y i)) l (𝓝 (F t x)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  obtain ⟨B,hB⟩ := H.bound
  have hh' : Tendsto (fun i => sqrt (2*h i)) l (𝓝 0) := by
    simpa using (hh.const_mul 2).sqrt
  have hin : (∫ _ : Construction.Pair, F t x ∂standard) = F t x := by
    rw [integral_const,probReal_univ,one_smul]
  rw [← hin]
  apply free_scaled (g:=fun i => F (u i)) (G:=fun _ => F t x) hi
    (he.mono fun _ hi => H.spatial hi) (he.mono fun _ hi => hB _ hi)
  intro z
  have hl : Tendsto (fun i => y i + sqrt (2*h i) • z) l (𝓝 x) := by
    simpa using hy.add (hh'.smul (tendsto_const_nhds (x:=z)))
  exact (H.cont t ht _).tendsto.comp (hu.prodMk_nhds hl)

end CornerRate.Sector
end Polygon
