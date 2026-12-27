import Polygon.CapacitySmoothSide
import Polygon.CapacityPersistence

/-! Simultaneous reconstruction of every open-side density from
compactly supported smooth measurements on the common disk. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters
open scoped Topology ENNReal

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {μ : ProbabilityMeasure Ω}
    {b : Y → Ω} {he : ∀ i, 0 < (P i).energy 0}

/-- A chart description of the limiting boundary law and its moving
open-side tests. The measures η are not assumed absolutely continuous. -/
def SmoothCut (D : Calculus C.inclusion Ω W) (μ : ProbabilityMeasure Ω)
    (b : Y → Ω) (n : ℕ) (s : Y → ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ (ν : Measure Y) (γ : Fin n → ℝ → Y) (η : Fin n → Measure ℝ)
      (f : Fin n → ℕ → ℝ → ℝ),
    (∀ᵐ y ∂ν, s y = 0) ∧ (∀ i, Measurable (γ i)) ∧
    (∀ i, ∀ x ∈ Ioo (0:ℝ) 1, s (γ i x) = fold x) ∧
    (∀ i, SmoothSide D μ (f i) q (η i)) ∧
    (μ : Measure Ω).comap b = ν + ∑ i, ((η i).restrict (Ioo 0 1)).map (γ i)

theorem SmoothCut.graphs (h : SmoothCut D μ b n s q)
    (hb : MeasurableEmbedding b) (hs : ∀ᵐ a ∂(μ : Measure Ω), a ∈ range b)
    (hq : Hinge.Weight q) (hl : LawsConverge D he id μ)
    {Λ : ℝ} (hΛ : Tendsto (fun i => x i 0) atTop (𝓝 Λ)) :
    GraphCut n s q ((μ : Measure Ω).comap b) := by
  obtain ⟨ν,γ,η,f,hν,hγ,hfold,hf,heq⟩ := h
  have hμ := hb.isProbabilityMeasure_comap hs
  have hzero := C.energy_zero (hΛ.abs.eventually_le_const (lt_add_one _))
  let F := fun i => normalized (f i) (fun j => (P j).energy 0)
  have hgraph (i) : Graph (F i) := (hf i).graph hq he
  obtain ⟨φ,u,hφ,hu⟩ := graphs_subseq hgraph
  have hfin (i) : η i (Ioo 0 1) < ⊤ := by
    let L := fun i => ((η i).restrict (Ioo 0 1)).map (γ i)
    have h₂ : (∑ i, L i) ≤ (μ : Measure Ω).comap b :=
      heq.symm ▸ Measure.le_add_left le_rfl
    have h₃ : L i ≤ (μ : Measure Ω).comap b :=
      le_trans (Finset.single_le_sum (f := L) (fun _ _ => bot_le) (Finset.mem_univ i)) h₂
    have ha := lt_of_le_of_lt (h₃ univ) (measure_lt_top _ _)
    unfold L at ha
    rwa [Measure.map_apply (hγ i) MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter] at ha
  refine ⟨ν,γ,η,(fun i => F i ∘ φ),hν,hγ,hfold,?_,?_,heq⟩
  · intro i
    have hc := (hf i).contact.normalize he
    obtain ⟨t,ht,hz⟩ := hc.touch
    exact ⟨fun r hr hre => hφ.tendsto_atTop.eventually (hc.interior r hr hre),
      t ∘ φ,ht.comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually hz⟩
  exact fun i => (hf i).strip hq hl hzero (hfin i) hφ (hu i).1 (hu i).2

theorem SmoothCut.subseq {φ : ℕ → ℕ} (h : SmoothCut D μ b n s q) (hφ : StrictMono φ) :
    SmoothCut (C := C.subseq hφ) D μ b n s q := by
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
