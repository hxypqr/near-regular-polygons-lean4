import Polygon.OrbitSectorEvents
import Polygon.OrbitSectorPieces

/-! # A scalar observation at the cut and subsequent normalized observations -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge.Scalar
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable (c : Cut) {h a b : ℝ}

def splitSet (h a b : ℝ) (I : Finset Time) (S : Time → Set ℝ) :
    Set (ℝ × Construction.Pair) :=
  {p | 0 < mid c h a b p.1 ∧ mid c h a b p.1 ∈ S c.point ∧
      p.2.1 ∈ bare (h*c.a) a (mid c h a b p.1) ∧
      p.2.2 ∈ events (h*c.b) (mid c h a b p.1) b I (S ∘ c.after)}

lemma split_meas (I : Finset Time) {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    MeasurableSet (splitSet c h a b I S) := by
  have hg : Measurable (fun p : ℝ × Construction.Pair => mid c h a b p.1) := by unfold mid; fun_prop
  have he : MeasurableSet {p : ℝ × Construction.Pair |
      p.2.1 ∈ bare (h*c.a) a (mid c h a b p.1)} := by
    simp_rw [bare_eq _ _ _ (fun _ => univ)]
    exact meas_events _ _ (fun _ => MeasurableSet.univ) measurable_const hg measurable_snd.fst
  exact (measurableSet_lt measurable_const hg).inter ((hg (hm c.point)).inter (he.inter
      (meas_events _ I (S:=S ∘ c.after) (fun _ => hm _) hg measurable_const measurable_snd.snd)))

lemma observation_iff (hh : 0 < h) (I : Finset Time) (S : Time → Set ℝ) (γ : RPath) :
    scalarLoop γ ∈ events h a b (insert c.point (I.image c.after)) S ↔
      (midpoint c γ,scalarLoop (c.first γ),scalarLoop (c.second γ)) ∈ splitSet c h a b I S := by
  constructor
  · rintro ⟨h₀,h₁⟩
    refine ⟨?_,?_,fun t => ?_,fun t => ?_,fun t ht => ?_⟩
    · rw [← pinned_mid _ _ _ _ hh]
      exact h₀ _
    · rw [← pinned_mid _ _ _ _ hh]
      exact h₁ _ (Finset.mem_insert_self ..)
    · rw [← pinned_first _ _ _ _ hh]
      exact h₀ _
    · rw [← pinned_second _ _ _ _ hh]
      exact h₀ _
    rw [← pinned_second _ _ _ _ hh]
    exact h₁ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))
  rintro ⟨_,h₀,h₁,h₂,h₃⟩
  constructor
  · intro t
    rcases c.cover t with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [pinned_first _ _ _ _ hh]; exact h₁ u
    rw [pinned_second _ _ _ _ hh]; exact h₂ u
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · rw [pinned_mid _ _ _ _ hh]
    exact h₀
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  rw [pinned_second _ _ _ _ hh]
  exact h₃ u hu

noncomputable def firstWeight (h a b : ℝ) (I : Finset Time) (S : Time → Set ℝ) (z : ℝ) :=
  (Ioi 0 ∩ S c.point).indicator
    (fun v => (1-exp (-2*a*v/(h*c.a))) * loops.real (events (h*c.b) v b I (S ∘ c.after)))
      (mid c h a b z)

lemma section_weight (hh : 0 < h) (ha : 0 < a) (I : Finset Time)
    (S : Time → Set ℝ) (z : ℝ) :
    (loops.prod loops).real (Prod.mk z ⁻¹' splitSet c h a b I S) = firstWeight c h a b I S z := by
  let v := mid c h a b z
  by_cases hv : v ∈ Ioi 0 ∩ S c.point
  · have he : Prod.mk z ⁻¹' splitSet c h a b I S =
        bare (h*c.a) a v ×ˢ events (h*c.b) v b I (S ∘ c.after) := by
      ext p
      exact (and_iff_right (show 0 < v from hv.1)).trans (and_iff_right hv.2)
    rw [he,firstWeight,indicator_of_mem hv,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]
    exact congrArg (· * loops.real (events (h*c.b) v b I (S ∘ c.after)))
      (measure_bare (mul_pos hh c.ha) ha hv.1)
  have he : Prod.mk z ⁻¹' splitSet c h a b I S = ∅ :=
    eq_empty_of_forall_notMem fun _ h => hv ⟨h.1,h.2.1⟩
  rw [he,firstWeight,indicator_of_notMem hv,measureReal_empty]

end Hinge.Tent.FourBridge.Scalar
end Polygon
