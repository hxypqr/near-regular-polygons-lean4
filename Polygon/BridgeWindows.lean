import Polygon.BridgeConditioning

/-! # Determining a law on paths by observations at interior times

Endpoints do not need to be observed. A countable dense set of interior
times gives a measurable embedding of the continuous path space. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

variable {n : ℕ} [NeZero n] {R : Body}

open MeasurableSpace

def window (I : Finset Time) (S : Time → Set ℝ) : Set Curve := {γ | ∀ t ∈ I, γ t ∈ S t}

lemma measurable_window {S : Time → Set ℝ} (hS : ∀ t, MeasurableSet (S t)) (I : Finset Time) :
    MeasurableSet (window I S) := by
  rw [window,setOf_forall]
  simp only [setOf_forall]
  exact MeasurableSet.biInter I.countable_toSet fun t _ => (continuous_eval_const t).measurable (hS t)

def windows : Set (Set Curve) :=
  {A | ∃ (I : Finset Time) (S : Time → Set ℝ), (∀ t ∈ I, t ∈ Ioo start finish) ∧
    (∀ t, MeasurableSet (S t)) ∧ window I S = A}

lemma all_window : (univ : Set Curve) ∈ windows :=
  ⟨∅,fun _ => univ,by simp,fun _ => MeasurableSet.univ,by simp [window]⟩

lemma windows_pi : IsPiSystem windows := by
  classical
  rintro _ ⟨I,S,hI,hS,rfl⟩ _ ⟨J,T,hJ,hT,rfl⟩ _
  refine ⟨I ∪ J,fun t => (if t ∈ I then S t else univ) ∩ (if t ∈ J then T t else univ),?_,?_,?_⟩
  · intro t ht
    exact (Finset.mem_union.mp ht).elim (hI t) (hJ t)
  · intro t
    dsimp only
    split_ifs <;> exact MeasurableSet.inter (by first | apply hS | exact .univ)
      (by first | apply hT | exact .univ)
  · ext f
    simp only [window,mem_setOf_eq,mem_inter_iff,Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun t ht => by simpa [ht] using (h t (.inl ht)).1,
        fun t ht => by simpa [ht] using (h t (.inr ht)).2⟩
    · rintro ⟨hs,ht⟩ t _
      constructor
      · split_ifs with h
        · exact hs t h
        · trivial
      · split_ifs with h
        · exact ht t h
        · trivial

lemma windows_generate : (inferInstance : MeasurableSpace Curve) = generateFrom windows := by
  obtain ⟨D,hD,h⟩ := TopologicalSpace.exists_countable_dense (Ioo start finish)
  haveI : Countable D := hD.to_subtype
  let ev (f : Curve) (t : D) := f t.val.val
  have hm : Measurable ev :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const t.val.val).measurable
  have hi : Function.Injective ev := by
    intro f g e
    have hd : EqOn (fun x : Ioo start finish => f x.val) (fun x => g x.val) D :=
      fun x hx => congrFun e ⟨x,hx⟩
    have hh : EqOn f g (Ioo start finish) := fun x hx =>
      hd.closure (f.continuous.comp continuous_subtype_val)
        (g.continuous.comp continuous_subtype_val) (h ⟨x,hx⟩)
    have ht := hh.closure f.continuous g.continuous
    rw [closure_Ioo (by intro e; have := congrArg Subtype.val e; norm_num [start,finish] at this : start ≠ finish)] at ht
    exact ContinuousMap.ext fun t => ht (show t ∈ Icc start finish from t.property)
  refine le_antisymm ?_ (generateFrom_le ?_)
  · rw [← (hm.measurableEmbedding hi).comap_eq,pi_eq_generateFrom_projections,
      comap_generateFrom]
    apply generateFrom_le
    rintro _ ⟨_,⟨t,A,ha,rfl⟩,rfl⟩
    apply measurableSet_generateFrom
    refine ⟨{t.val.val},fun _ => A,?_,fun _ => ha,?_⟩
    · simpa only [Finset.mem_singleton,forall_eq] using t.val.property
    · ext f
      simp [window,ev]
  · rintro _ ⟨I,S,_,hS,rfl⟩
    exact measurable_window hS I

theorem windows_ext {μ ν : Measure Curve} [IsFiniteMeasure μ]
    (h : ∀ I S, (∀ t ∈ I, t ∈ Ioo start finish) → (∀ t, MeasurableSet (S t)) →
      μ (window I S) = ν (window I S)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion windows (fun _ => univ)
    windows_generate windows_pi (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩)
    (fun _ => all_window) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨I,S,hI,hS,rfl⟩
  exact h I S hI hS

end Polygon.Hinge.Tent.FourBridge
