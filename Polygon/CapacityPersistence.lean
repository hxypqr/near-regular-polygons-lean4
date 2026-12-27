import Polygon.CapacityMeasured

/-! The physical chart hypotheses persist on every subsequence.
This permits constructing the charts before extracting a weak limit. -/
noncomputable section
namespace Polygon.Capacity
open Filter Side MeasureTheory

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {μ : ProbabilityMeasure Ω}
    {b : Y → Ω} {φ : ℕ → ℕ}

lemma uniform_subseq {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (h : TendstoUniformlyOn F f atTop S) (hφ : StrictMono φ) :
    TendstoUniformlyOn (F ∘ φ) f atTop S :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

theorem MeasuredCut.subseq (h : MeasuredCut D μ b n s q) (hφ : StrictMono φ) :
    MeasuredCut (C := C.subseq hφ) D μ b n s q := by
  obtain ⟨ν,γ,η,f,hν,hγ,hfold,hf,he⟩ := h
  refine ⟨ν,γ,η,fun i => f i ∘ φ,hν,hγ,hfold,?_,he⟩
  intro i
  have hφ' := hφ.tendsto_atTop
  have hc := (hf i).contact
  obtain ⟨t,ht,hz⟩ := hc.touch
  refine ⟨⟨fun r hr hre => hφ'.eventually (hc.interior r hr hre),
      t ∘ φ,ht.comp hφ',hφ'.eventually hz⟩,
    fun a b ha hab hb => uniform_subseq ((hf i).thin a b ha hab hb) hφ,?_⟩
  intro a b ha hab hb
  obtain ⟨G,hG,hp⟩ := (hf i).patches a b ha hab hb
  refine ⟨G ∘ φ,⟨hφ'.eventually hG.cont,uniform_subseq hG.base hφ,?_⟩,
    hφ'.eventually hp.subset,?_⟩
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hG.vertical ε hε
    exact ⟨δ,hδ,hφ'.eventually hd⟩
  intro χ hχ hs
  obtain ⟨t',u,z,hu,hm,hT,hid⟩ := hp.tests χ hχ hs
  obtain ⟨r,A,hr,hre,hA,hv⟩ := hT
  exact ⟨t',u ∘ φ,z ∘ φ,hu.comp hφ',hm,⟨r,A,hr,hre,hA,hφ'.eventually hv⟩,
    hφ'.eventually hid⟩

end Polygon.Capacity
