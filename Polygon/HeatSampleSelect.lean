import Polygon.JetSpan

/-! # Sampling an analytic family of heat rows

In finite dimension the span on a set of positive times with an
interior accumulation point is already the full positive-time span.
This uses analytic continuation in the quotient by the observed span.
Distinct times can then be chosen by basis extraction. -/

noncomputable section
namespace Polygon.HeatSample
open Set Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {a : ℝ → V}

theorem select {S : Set ℝ} (hs : Submodule.span ℝ (a '' S) = ⊤) :
    ∃ t : Fin (Module.finrank ℝ V) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ S) ∧
      Submodule.span ℝ (Set.range (a ∘ t)) = ⊤ := by
  obtain ⟨t,ht,hi,_,he⟩ := JetSpan.select_basis (J:=a) (I:=S) rfl hs
  exact ⟨t,hi,ht,he⟩

theorem span_of_accumulation (ha : ∀ t, 0 < t → AnalyticAt ℝ a t)
    {S : Set ℝ} (hS : S ⊆ Ioi 0) {w : ℝ} (hw : 0 < w)
    (hwS : ∃ᶠ t in 𝓝[≠] w, t ∈ S) :
    Submodule.span ℝ (a '' S) = Submodule.span ℝ (a '' Ioi 0) := by
  refine le_antisymm (Submodule.span_mono (image_mono hS)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,ht,rfl⟩
  exact JetSpan.analytic_mem (J:=a) (S:=Submodule.span ℝ (a '' S)) ha hw
    (hwS.mono fun s hs => Submodule.subset_span ⟨s,hs,rfl⟩) t ht

theorem restrict_span (hs : Submodule.span ℝ (a '' Ioi 0) = ⊤)
    (ha : ∀ t, 0 < t → AnalyticAt ℝ a t) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    Submodule.span ℝ (a '' Ioo u v) = ⊤ := by
  obtain ⟨w,huw,hwv⟩ := exists_between hv
  have hw : ∀ᶠ t in 𝓝[≠] w, t ∈ Ioo u v :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds huw hwv)
  exact (span_of_accumulation (S:=Ioo u v) ha (fun _ h => hu.trans_lt h.1)
    (hu.trans_lt huw) hw.frequently).trans hs

theorem interval_basis (hs : Submodule.span ℝ (a '' Ioi 0) = ⊤)
    (ha : ∀ t, 0 < t → AnalyticAt ℝ a t) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    ∃ t : Fin (Module.finrank ℝ V) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo u v) ∧
      Submodule.span ℝ (Set.range (a ∘ t)) = ⊤ :=
  select (restrict_span hs ha hu hv)

end Polygon.HeatSample
