import Polygon.CapacityPatchLimit
import Polygon.CapacitySmoothMass

/-! Smooth tests suffice to identify the law. The strip energy bound is
independent of the test, so it controls the normalized heights first. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side
open scoped Topology ENNReal ContDiff

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {μ : ProbabilityMeasure Ω}
    {f : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {η : Measure ℝ}
    {G : ℕ → ℝ → ℝ → ℝ} {a b : ℝ}

/-- A weighted patch is recorded by squared smooth tests supported
in the corresponding coordinate interval. The tests on the disk can
move with the chart. The identity involves physical energies and the
unscaled height of the cut. -/
structure SmoothPatch (D : Calculus C.inclusion Ω W) (μ : ProbabilityMeasure Ω)
    (f : ℕ → ℝ → ℝ) (η : Measure ℝ) (G : ℕ → ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  subset : ∀ᶠ i in atTop, stripEnergy (G i) (f i) a b ≤ (P i).energy 0
  tests : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo a b →
    ∃ (t : C(Ω,ℝ)) (u : ℕ → C(Ω,ℝ)) (z : ℕ → ℝ),
      Tendsto u atTop (𝓝 t) ∧
      (∫ y, (t y)^2 ∂(μ : Measure Ω)) = (∫ x in Ioo (0:ℝ) 1, (χ x)^2 ∂η) ∧
      TraceTest D f z ∧
      ∀ᶠ i in atTop, (∫ y, (u i y)^2 ∂D.density ((P i).missing 0)) =
        (∫ x in a..b, (χ x)^2 * ∫ y in (0:ℝ)..f i x, G i x y) + z i

structure SmoothSide (D : Calculus C.inclusion Ω W) (μ : ProbabilityMeasure Ω)
    (f : ℕ → ℝ → ℝ) (q : ℝ → ℝ) (η : Measure ℝ) : Prop where
  contact : Contact f
  thin : ∀ a b, 0 < a → a < b → b < 1 → TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b)
  patches : ∀ a b, 0 < a → a < b → b < 1 →
    ∃ G, Side.Field G (fun x => q (fold x)) a b ∧ SmoothPatch D μ f η G a b

theorem SmoothSide.graph (H : SmoothSide D μ f q η) (hq : Hinge.Weight q)
    (he : ∀ i, 0 < (P i).energy 0) :
    Graph (normalized f (fun i => (P i).energy 0)) := by
  have hc := H.contact.normalize he
  refine ⟨?_,hc.touch⟩
  intro r hr hre
  have ha : 0 < edge-r := sub_pos.mpr hre
  have hb : edge+r < 1 := by unfold edge at hre ⊢; linarith
  have hab : edge-r < edge+r := by linarith
  obtain ⟨G,hG,hpatch⟩ := H.patches _ _ ha hab hb
  have hu := hpatch.subset.mono fun i hi => (div_le_one (he i)).mpr hi
  obtain ⟨M,hM⟩ := area_bound H.contact he ha hab hb hq hG (H.thin _ _ ha hab hb) hu
  refine ⟨M,?_⟩
  filter_upwards [hM,hc.interior _ hr hre,hc.compact ha hab hb] with i hi hconv hcont
  exact ⟨hconv.1,hconv.2,hcont.1.intervalIntegrable_of_Icc hab.le,hi⟩

variable {he : ∀ i, 0 < (P i).energy 0}

theorem SmoothSide.test (H : SmoothSide D μ f q η) (hq : Hinge.Weight q)
    (hl : LawsConverge D he id μ) (hzero : Tendsto (fun i => (P i).energy 0) atTop (𝓝 0))
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo a b) :
    Tendsto (fun i => ∫ x in a..b, q (fold x) *
      ((χ x)^2 * normalized f (fun i => (P i).energy 0) i x)) atTop
      (𝓝 (∫ x in Ioo 0 1, (χ x)^2 ∂η)) := by
  obtain ⟨G,hG,hpatch⟩ := H.patches a b ha hab hb
  obtain ⟨t,u,z,ht,heq,hT,hid⟩ := hpatch.tests χ hc hs
  have hv := (hl.varying ht).sub ((hT.cutoff he (H.graph hq he)).small he hzero)
  rw [sub_zero,heq] at hv
  let F := fun i x => (χ x)^2 * normalized f (fun i => (P i).energy 0) i x
  have hF : ∀ᶠ i in atTop, ContinuousOn (F i) (Icc a b) ∧ ∀ x ∈ Icc a b, 0 ≤ F i x := by
    filter_upwards [(H.contact.normalize he).compact ha hab hb] with i hi
    exact ⟨(hc.continuous.pow 2).continuousOn.mul hi.1,fun _ hx => mul_nonneg (sq_nonneg _) (hi.2 _ hx)⟩
  have h₁ := H.contact.compact ha hab hb
  have hw := hG.limit (h₁.mono fun _ hi => hi.2) (H.thin a b ha hab hb)
  have hcont : ∀ᶠ i in atTop, ContinuousOn (Side.average (G i) (f i)) (Icc a b) :=
    (hG.cont.and h₁).mono fun _ hi => average_cont hi.1 hi.2.1
  obtain ⟨hqc,hqp⟩ := weight_inside hq ha hb
  apply weights_limit hab.le hF hcont hqc hqp hw
  refine hv.congr' ?_
  filter_upwards [hid] with i hi
  dsimp only [id_eq]
  rw [hi,add_div,add_sub_cancel_right,scaled_test]
  rfl

theorem SmoothSide.strip (H : SmoothSide D μ f q η) (hq : Hinge.Weight q)
    (hl : LawsConverge D he id μ) (hzero : Tendsto (fun i => (P i).energy 0) atTop (𝓝 0))
    (hη : η (Ioo 0 1) < ⊤)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {h : ℝ → ℝ} (hh : Full h)
    (ht : TendstoLocallyUniformlyOn ((normalized f (fun i => (P i).energy 0)) ∘ φ) h
      atTop (Ioo 0 1)) :
    StripMass q ((normalized f (fun i => (P i).energy 0)) ∘ φ) η := by
  intro c d hc hcd hd
  obtain ⟨a,ha,hac⟩ := exists_between hc
  obtain ⟨b,hdb,hb⟩ := exists_between hd
  have hab := hac.trans (hcd.trans hdb)
  have hw : ContinuousOn (fun x => q (fold x)) (Ioo 0 1) :=
    hq.cont.comp fold_cont.continuousOn (fun _ hx => Ioc_subset_Icc_self (fold_interior hx))
  have hp : ContinuousOn (fun x => q (fold x) * h x) (Icc a b) :=
    (hw.mul (hh.convex.continuousOn isOpen_Ioo)).mono (Icc_subset_Ioo ha hb)
  have hgraph := H.graph hq he
  have heq : η.real (Ioc c d) = ∫ x in c..d, q (fold x) * h x := by
    refine smooth_mass hη ha hac hcd hdb hb hp ?_
    intro χ hχ hs
    have h₁ := (H.test hq hl hzero ha hab hb χ hχ hs).comp hφ.tendsto_atTop
    have h₂ := hgraph.integrals hφ ht (((hχ.continuous.pow 2).continuousOn).mul hw) ha hab hb
    simp only [Pi.mul_apply,Pi.pow_apply,mul_assoc] at h₂
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards with i
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [Function.comp_apply]
    ring
  rw [heq]
  exact hgraph.integrals hφ ht hw hc hcd hd

end Polygon.Capacity
