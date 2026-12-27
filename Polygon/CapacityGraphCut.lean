import Polygon.CapacityContact

/-! The projected spectral response from local strip information.
Profiles on all sides are obtained on the same subsequence. -/
noncomputable section
namespace Polygon.Capacity
open Side Clusters MeasureTheory Filter Set
open scoped ENNReal

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {q : ℝ → ℝ} {μ : Measure Y}

/-- The measured open-side masses are limits of the areas of the
normalized cut graphs against q on each fixed interior subinterval.
There is no assumption on the graphs near a vertex. -/
def GraphCut (n : ℕ) (s : Y → ℝ) (q : ℝ → ℝ) (μ : Measure Y) : Prop :=
  ∃ (ν : Measure Y) (γ : Fin n → ℝ → Y) (η : Fin n → Measure ℝ)
      (F : Fin n → ℕ → ℝ → ℝ),
    (∀ᵐ y ∂ν, s y = 0) ∧ (∀ i, Measurable (γ i)) ∧
    (∀ i, ∀ x ∈ Ioo (0:ℝ) 1, s (γ i x) = fold x) ∧
    (∀ i, Contact (F i)) ∧ (∀ i, StripMass q (F i) (η i)) ∧
    μ = ν + ∑ i, ((η i).restrict (Ioo 0 1)).map (γ i)

theorem GraphCut.edges (hμ : GraphCut n s q μ) [IsFiniteMeasure μ]
    (hq : Hinge.Weight q) : EdgeCut n s q μ := by
  obtain ⟨ν,γ,η,F,hν,hγ,hfold,hF,hm,he⟩ := hμ
  have H (i) := (hF i).graph hq (hm i)
  obtain ⟨φ,h,hφ,hlim⟩ := graphs_subseq H
  refine ⟨ν,γ,h,hν,hγ,hfold,fun i => (hlim i).1,he.trans ?_⟩
  refine congrArg (ν + ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hfin : η i (Ioo 0 1) < ⊤ := by
    let L := fun i => ((η i).restrict (Ioo 0 1)).map (γ i)
    have h₂ : (∑ i, L i) ≤ μ := he.symm ▸ Measure.le_add_left le_rfl
    have h₃ : L i ≤ μ :=
      le_trans (Finset.single_le_sum (f := L) (fun _ _ => bot_le) (Finset.mem_univ i)) h₂
    have ha := lt_of_le_of_lt (h₃ univ) (measure_lt_top μ _)
    unfold L at ha
    rwa [Measure.map_apply (hγ i) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] at ha
  rw [(H i).measure hφ (hlim i).2 (hlim i).1 hq hfin (hm i)]
  rfl

theorem GraphCut.hinge (hμ : GraphCut n s q μ) [IsFiniteMeasure μ]
    (hq : Hinge.Weight q) (hs : Measurable s) (hr : ∀ y, s y ∈ Icc 0 edge) :
    HingeCut s q μ := (hμ.edges hq).hinge hq hs hr

variable {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

theorem PDEInputs.of_graphs {s : Boundary R → ℝ} (h : PDEInputs U g (GraphCut n s q))
    (hq : Hinge.Weight q) (hs : Measurable s) (hr : ∀ y, s y ∈ Icc 0 edge) :
    PDEInputs U g (HingeCut s q) := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr',hM,hoff,ha,hsec⟩ :=
    h K hK hp
  refine ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr',hM,hoff,?_,hsec⟩
  intro e φ μ hφ hw hsupport
  have := hb.isProbabilityMeasure_comap hsupport
  exact (ha e φ μ hφ hw hsupport).hinge hq hs hr

end Polygon.Capacity
