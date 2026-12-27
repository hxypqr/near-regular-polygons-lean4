import Polygon.OrbitMobileMassCharts

/-! # Full signed trace estimate with moving gates, moving samples and phase

This is the orbit-mass step of the comparison. The actual word symbols
may be replaced by their moving sampled values with local rate errors.
The sum has the same error order and requires no multiplicity factors. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical ContDiff
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)} {x z : space 6} {k : ℕ}

namespace HexSamples
variable (A : HexSamples P r F) (B : Mobile Y Z)

private theorem signed_rate (hP : P.t < 1) (C : Cutoff) (x : space 6)
    (f : ∀ E, Y.SlotWord (F E) → ℝ → ℝ → ℂ)
    (hf : ∀ E, Isolated E → ∀ w : Y.SlotWord (F E),
      Rate (target 3) (fun h s => f E w h s -
        ∑ i, A.mobileMass B 0 E w i • hexDensity j C x i h s)) :
    Rate (target 3) (fun h s =>
      (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
        ∑ w, f E w h s) - ∑ i, baseLength (trials j) • hexDensity j C x i h s) := by
  let g E h s := ∑ i, (∑ w, A.mobileMass B 0 E w i) • hexDensity j C x i h s
  have he (E) (hE : Isolated E) :
      Rate (target 3) (fun h s => (∑ w, f E w h s) - g E h s) := by
    obtain ⟨K,hK⟩ := Rate.sum Finset.univ _ (fun w _ => hf E hE w)
    refine ⟨K,?_⟩
    filter_upwards [hK] with h hh s hs
    have ht := hh s hs
    rw [Finset.sum_sub_distrib] at ht
    unfold g
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i w =>
      A.mobileMass B 0 E w i • hexDensity j C x i h s)]
    exact ht
  have hh : Rate (target 3) (fun h s =>
      (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
        ∑ w, f E w h s) -
      ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * g E h s) := by
    simp_rw [←Finset.sum_sub_distrib,←mul_sub]
    exact Rate.sum _ _ fun S hS => Rate.sum _ _ fun E hE => constant_rate
      (he E (CornerCutoff.erased_isolated hS hE)) _
  obtain ⟨K,hK⟩ := hh
  refine ⟨K,?_⟩
  filter_upwards [hK] with h ht s hs
  have he' := ht s hs
  unfold g at he'
  rw [A.mobile_densities B hP B.ready.self_of_nhds (fun i => hexDensity j C x i h s)] at he'
  exact he'

/-- The sampled model itself, allowing arbitrary simultaneous motions
of the individual sites and a separate retiming for each trajectory. -/
theorem travelling_phase (hP : P.t < 1) (C : Cutoff) (x : space 6)
    (V : ∀ E, Y.SlotWord (F E) → Fin 48 → ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane)
    (hV : ∀ E, ∀ hE : Isolated E, ∀ w i, A.Moving hE i (V E w i)) :
    Rate (target 3) (fun h s =>
      (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
        ∑ w : Y.SlotWord (F E), ∑ i, travellingMass (F:=F) (E:=E) B r w (V E w i) x h s •
          hexDensity j C x i h s) -
        ∑ i, baseLength (trials j) • hexDensity j C x i h s) := by
  refine A.signed_rate B hP C x (fun E w h s => ∑ i,
    travellingMass (F:=F) (E:=E) B r w (V E w i) x h s • hexDensity j C x i h s) ?_
  intro E hE w
  simp_rw [← Finset.sum_sub_distrib]
  exact Rate.sum _ _ fun i _ => (hV E hE w i).travelling_rate B w C x

/-- Aggregate local estimates for the word functions of a moving trace.
Words with a corner label have identically zero sampled contribution. -/
theorem travelling_trace (hP : P.t < 1) (C : Cutoff) (x : space 6)
    (f : ∀ E, Y.SlotWord (F E) → ℝ → ℝ → ℂ)
    (h₀ : ∀ E, Isolated E → ∀ w : Y.SlotWord (F E),
      (¬∀ l, ¬Y.nearTip r (w l)) → Rate (target 3) (f E w))
    (hf : ∀ E, ∀ hE : Isolated E, ∀ w : Y.SlotWord (F E), (∀ l, ¬Y.nearTip r (w l)) →
      ∃ V : Fin 48 → ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane,
        (∀ i, A.Moving hE i (V i)) ∧
        Rate (target 3) (fun h s => f E w h s -
          ∑ i, travellingMass (F:=F) (E:=E) B r w (V i) x h s • hexDensity j C x i h s)) :
    Rate (target 3) (fun h s =>
      (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
        ∑ w, f E w h s) - ∑ i, baseLength (trials j) • hexDensity j C x i h s) := by
  refine A.signed_rate B hP C x f ?_
  intro E hE w
  by_cases hw : ∀ l, ¬Y.nearTip r (w l)
  · obtain ⟨V,hV,he⟩ := hf E hE w hw
    have hq : Rate (target 3) (fun h s =>
        (∑ i, travellingMass (F:=F) (E:=E) B r w (V i) x h s • hexDensity j C x i h s) -
          ∑ i, A.mobileMass B 0 E w i • hexDensity j C x i h s) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Rate.sum _ _ fun i _ => (hV i).travelling_rate B w C x
    simpa only [sub_add_sub_cancel] using he.add hq
  simp only [A.mobileMass_zero B 0 hw,zero_smul,Finset.sum_const_zero,sub_zero]
  exact h₀ E hE w hw

/-- A block with neither a stationary sheet nor an interior passage
can be discarded. The remaining blocks may be analyzed separately. -/
theorem truncated_of_mobile (hP : P.t < 1) (hv : ThreeVisits Y r Z σ η U)
    (H : HexModels Y r Z σ η U) {hc : Away C} (hk : target 3 ≤ k)
    (hb : ∀ E, Isolated E → ∀ (w : Y.SlotWord (F E)) (i : Fin 48),
      (H.matching (F E) w i).Nonempty ∨ A.Passage Y E w i →
      Rate (target 3) (fun h s => H.block (F E) w i hc D x k h s -
        A.mobileMass B 0 E w i • hexDensity j C x i h s)) :
    Y.TruncatedComparison (Hexagon.Physical.family (trials_pos j)) r F Z σ η U hc D x := by
  let f := fun E (w : Y.SlotWord (F E)) h s => A.retainedValue Z σ η U hc D x E w k h s
  have he : ∀ E, Isolated E → ∀ w : Y.SlotWord (F E), Rate (target 3) (fun h s =>
      f E w h s - ∑ i, A.mobileMass B 0 E w i • hexDensity j C x i h s) := by
    intro E hE w
    let g := fun i h s => H.block (F E) w i hc D x k h s -
      A.mobileMass B 0 E w i • hexDensity j C x i h s
    have hg (i : Fin 48) : Rate (target 3) (g i) := by
      by_cases h : (H.matching (F E) w i).Nonempty ∨ A.Passage Y E w i
      · exact hb E hE w i h
      obtain ⟨hm,hn⟩ := not_or.mp h
      have hz := Finset.not_nonempty_iff_eq_empty.mp hm
      exact ⟨0,Eventually.of_forall fun h s _ => by
        simp [g,HexModels.block,hz,A.mobileMass_zero_of_no_passage B hn]⟩
    obtain ⟨K,hK⟩ := Rate.sum Finset.univ g (fun i _ => hg i)
    refine ⟨K,?_⟩
    filter_upwards [hK] with h hh s hs
    have he' := hh s hs
    simp only [g,Finset.sum_sub_distrib] at he'
    rw [H.sum_block hv A] at he'
    exact he'
  obtain ⟨K,hK⟩ := A.signed_rate B hP C x f he
  refine ⟨k,hk,K,?_⟩
  filter_upwards [hK] with h hh s hs
  have ht := hh s hs
  simp only [f,retainedValue,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at ht
  exact ht

open scoped SchwartzMap in
/-- Uniform normal charts on the occupied blocks suffice. In this
version the sampled factors and the phase move together, and there may
also be a local error before reduction to a weighted chart integral. -/
theorem truncated_of_mobile_charts (hP : P.t < 1) (hv : ThreeVisits Y r Z σ η U)
    (H : HexModels Y r Z σ η U) {hc : Away C} (hk : target 3 ≤ k)
    (hb : let M := Hexagon.Physical.family (trials_pos j)
      ∀ E, ∀ hE : Isolated E, ∀ (w : Y.SlotWord (F E)) (i : Fin 48),
      (H.matching (F E) w i).Nonempty ∨ A.Passage Y E w i →
      ∃ (V : ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane) (f : ℝ → ℝ → ℂ)
        (K : Set 𝓢(NormalForm.E 2, ℂ)) (b : ℝ), A.Moving hE i V ∧ IsCompact K ∧ 0 ≤ b ∧
        Rate (target 3) (fun h s => H.block (F E) w i hc D x k h s - f h s) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∃ G : ℝ → ℝ → ℂ,
          Admissible M.L G ∧ f h s = average M.L G ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 M.L), ∀ᵐ p : ℝ,
            (C.band.weight p = 0 ∧ G t p = 0) ∨
            Nonempty (WeightedChart (M.circuits i) C M.L h p (s • x) K b
              (B.gateProduct r (h • s • x) (V h s t) w) (G t p))) :
    Y.TruncatedComparison (Hexagon.Physical.family (trials_pos j)) r F Z σ η U hc D x := by
  refine A.truncated_of_mobile B hP hv H hk ?_
  intro E hE w i hi
  obtain ⟨V,f,K,b,hV,hK,hb',hr,hg⟩ := hb E hE w i hi
  simpa only [sub_add_sub_cancel] using hr.add
    (hV.chart_rate (C:=C) (x:=x) (f:=f) B w hb' hK hg)

end HexSamples
end Polygon.Transfer.NormalForm.Sectors
