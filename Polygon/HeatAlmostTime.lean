import Polygon.Basic

/-! # Almost every tuple of heat times

Splitting off the first coordinate gives the product-measure induction.
A new analytic row avoids the annihilators of any prescribed finite set of
nonzero directions almost everywhere. Coincident times form a finite union
of proper linear subspaces. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology MeasureTheory Set

theorem ae_cons {d : ℕ} {P : (Fin (d+1) → ℝ) → Prop}
    (hm : MeasurableSet {x | P x})
    (h : ∀ᵐ s : ℝ ∂volume, ∀ᵐ t : Fin d → ℝ ∂volume, P (Fin.cons s t)) :
    ∀ᵐ x ∂volume, P x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have hi (z : ℝ × (Fin d → ℝ)) : e.symm z = Fin.cons z.1 z.2 := by
    exact Fin.insertNth_zero' _ _
  have ha : ∀ᵐ z ∂volume, P (e.symm z) := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun z => P (e.symm z))
      (hm.preimage e.symm.measurable)).mpr
    simpa only [hi] using h
  rw [← he.map_eq] at ha
  simpa only [MeasurableEquiv.symm_apply_apply] using
    (ae_of_ae_map he.measurable.aemeasurable ha)

theorem avoid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℝ → E →L[ℝ] ℝ} (ha : ∀ t, 0 < t → AnalyticAt ℝ a t)
    (hs : Submodule.span ℝ (a '' Set.Ioi 0) = ⊤) (B : Finset E)
    (hb : ∀ v ∈ B, v ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, 0 < t → ∀ v ∈ B, a t v ≠ 0 := by
  apply (ae_restrict_iff' (measurableSet_Ioi (a := (0:ℝ)))).mp
  apply B.eventually_all.mpr
  intro v hv
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have hp : ∃ t ∈ Ioi (0:ℝ), L (a t) ≠ 0 := by
    by_contra! h
    have hk : Submodule.span ℝ (a '' Ioi 0) ≤ LinearMap.ker L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      exact h t ht
    rw [hs] at hk
    obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr (hb v hv))
    have hz : g v = 0 := hk (Submodule.mem_top (x:=g))
    exact hb v hv (norm_eq_zero.mp (hg.symm.trans hz))
  obtain ⟨t,ht,hv⟩ := hp
  have hf : AnalyticOnNhd ℝ (L ∘ a) (Ioi 0) := fun u hu =>
    (L.analyticAt _).comp (ha u hu)
  exact ae_restrict_le_codiscreteWithin measurableSet_Ioi
    (hf.preimage_zero_mem_codiscreteWithin hv ht isConnected_Ioi)

theorem ae_injective (d : ℕ) : ∀ᵐ t : Fin d → ℝ ∂volume, Function.Injective t := by
  have h : ∀ᵐ t : Fin d → ℝ ∂volume, ∀ i j : Fin d, i ≠ j → t i ≠ t j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    let ev := LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℝ)
    let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := ev i - ev j
    have hk : LinearMap.ker L ≠ ⊤ := by
      intro he
      have hh : Pi.single i (1:ℝ) ∈ LinearMap.ker L := by rw [he];exact Submodule.mem_top
      rw [LinearMap.mem_ker] at hh
      change (Pi.single i 1 : Fin d → ℝ) i - (Pi.single i 1 : Fin d → ℝ) j = 0 at hh
      rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hij),sub_zero] at hh
      exact one_ne_zero hh
    have he : ∀ᵐ t : Fin d → ℝ ∂volume, t ∉ LinearMap.ker L := by
      rw [ae_iff]
      simp only [not_not]
      exact Measure.addHaar_submodule volume _ hk
    filter_upwards [he] with t ht _ h
    exact ht (LinearMap.mem_ker.mpr (sub_eq_zero.mpr h))
  filter_upwards [h] with t ht i j hij
  exact by_contra fun hne => ht i j hne hij

end Polygon.HeatSample

