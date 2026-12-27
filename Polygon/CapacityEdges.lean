import Polygon.CapacityEdge

/-! The measure-level version of the cut criterion. Vertex masses are
arbitrary. Each side needs a nonnegative convex graph vanishing at its
contact midpoint, with no endpoint regularity hypothesis. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory Set Filter Side
open scoped ENNReal

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {q : ℝ → ℝ} {μ : Measure Y}

/-- Decomposition into a measure supported on vertices and the
pushforwards of the open-side densities. -/
def EdgeCut (n : ℕ) (s : Y → ℝ) (q : ℝ → ℝ) (μ : Measure Y) : Prop :=
  ∃ (ν : Measure Y) (γ : Fin n → ℝ → Y) (h : Fin n → ℝ → ℝ),
    (∀ᵐ y ∂ν, s y = 0) ∧ (∀ i, Measurable (γ i)) ∧
    (∀ i, ∀ x ∈ Ioo (0:ℝ) 1, s (γ i x) = fold x) ∧
    (∀ i, Full (h i)) ∧ μ = ν + ∑ i, law (γ i) q (h i)

lemma meas_fold {f : ℝ → ℝ} (hs : Measurable s) (hr : ∀ y, s y ∈ Icc 0 edge)
    (hf : ContinuousOn f (Icc 0 edge)) : Measurable (fun y => f (s y)) := by
  let F := (Icc 0 edge).piecewise f (fun _ => 0)
  have hm : Measurable F :=
    hf.measurable_piecewise continuousOn_const measurableSet_Icc
  have he : (fun y => f (s y)) = F ∘ s := by
    funext y
    exact (piecewise_eq_of_mem _ f (fun _ => 0) (hr y)).symm
  exact he.symm ▸ hm.comp hs

theorem EdgeCut.sides (hμ : EdgeCut n s q μ) [IsFiniteMeasure μ]
    (hq : Hinge.Weight q) (hs : Measurable s) (hr : ∀ y, s y ∈ Icc 0 edge) :
    SideCut n s q μ := by
  obtain ⟨ν,γ,h,hν,hγ,hfold,hh,he⟩ := hμ
  let L := fun i => law (γ i) q (h i)
  have h₁ : ν ≤ μ := he.symm ▸ Measure.le_add_right le_rfl
  have h₂ : (∑ i, L i) ≤ μ := he.symm ▸ Measure.le_add_left le_rfl
  have h₃ (i) : L i ≤ μ :=
    le_trans (Finset.single_le_sum (f := L) (fun _ _ => bot_le) (Finset.mem_univ i)) h₂
  refine ⟨ν.real univ,h,measureReal_nonneg,hh,fun i => law_integrable hq (hh i) (hγ i)
    (lt_of_le_of_lt (h₃ i univ) (measure_lt_top μ _)),?_⟩
  intro f hf
  have hm := meas_fold hs hr hf
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hi : Integrable (fun y => f (s y)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall (fun y => hM _ (hr y)))
  have ht : (∫ y, f (s y) ∂ν) = ν.real univ * f 0 := by
    have hconst : (fun y => f (s y)) =ᵐ[ν] fun _ => f 0 :=
      hν.mono fun _ hy => congrArg f hy
    rw [integral_congr_ae hconst,integral_const,smul_eq_mul]
  rw [he,integral_add_measure (hi.mono_measure h₁) (hi.mono_measure h₂),ht,
    integral_finsetSum_measure (fun i _ => hi.mono_measure (h₃ i))]
  exact congrArg (ν.real univ * f 0 + ·)
    (Finset.sum_congr rfl fun i _ => law_eval hq (hh i) (hγ i) (hfold i) hm)

theorem EdgeCut.hinge (hμ : EdgeCut n s q μ) [IsFiniteMeasure μ]
    (hq : Hinge.Weight q) (hs : Measurable s) (hr : ∀ y, s y ∈ Icc 0 edge) :
    HingeCut s q μ := (hμ.sides hq hs hr).hinge hq.cont

variable {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

theorem PDEInputs.of_edges {s : Boundary R → ℝ} (h : PDEInputs U g (EdgeCut n s q))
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
