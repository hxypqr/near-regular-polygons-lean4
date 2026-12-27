import Polygon.OrbitHexWindowExactWordMass

/-! # Reduction to a comparison in each physical slot word

The model masses are fixed products of the actual masks pulled back to
the physical circuit. No sum of unknown multiplicities occurs in the
comparison. Words with even one near-tip mask have zero weight on both
sides, and are removed here. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {hc : Away C}

namespace HexSamples
variable (A : HexSamples P r F)

def retainedValue (A : HexSamples P r F) (Z : Slab) (σ : Accuracy P) (η : ℝ) (U : Y.Anchors)
    (hc : Away C) (D : Cutoff) (x : space 6) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (F E))
    (k : ℕ) (h s : ℝ) : ℂ :=
  let _ := A
  let M := Hexagon.Physical.family (trials_pos j)
  if w ∈ Y.tipSlots r Z σ η (F E) then
    Y.truncatedLeading 3 U Z (adjusted M hc) D x (F E) w k h s
  else 0

def WordRates (Z : Slab) (σ : Accuracy P) (η : ℝ) (U : Y.Anchors)
    (hc : Away C) (D : Cutoff) (x : space 6) (k : ℕ) :=
  ∀ E, Isolated E → ∀ w : Y.SlotWord (F E), (∀ i, ¬Y.nearTip r (w i)) →
    Rate (target 3) (fun h s =>
      A.retainedValue Z σ η U hc D x E w k h s -
        ∑ i, A.mass Y E w i • hexDensity j C x i h s)

lemma mass_zero {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)}
    (hn' : ¬ ∀ i, ¬Y.nearTip r (w i)) (i : Fin 48) :
    A.mass Y E w i = 0 := by
  push Not at hn'
  obtain ⟨l,hl⟩ := hn'
  have he t : A.weights Y E w i t = 0 := by
    unfold weights
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ l)
      exact if_pos hl
    exact rfl
  simp [mass,he]

lemma retainedValue_zero {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)}
    (hn' : ¬ ∀ i, ¬Y.nearTip r (w i)) (h s : ℝ) :
    A.retainedValue Z σ η U hc D x E w k h s = 0 := by
  have he : w ∉ Y.tipSlots r Z σ η (F E) := fun h =>
    hn' (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
  simp [retainedValue,he]

variable {A}

theorem WordRates.schedule (hw : A.WordRates Z σ η U hc D x k)
    (E : Finset (Fin (P.n+1))) (hE : Isolated E) :
    let M := Hexagon.Physical.family (trials_pos j)
    Rate (target 3) (fun h s =>
      (∑ w ∈ Y.tipSlots r Z σ η (F E),
        Y.truncatedLeading 3 U Z (adjusted M hc) D x (F E) w k h s) -
      ∑ i, (∑ w, A.mass Y E w i) • hexDensity j C x i h s) := by
  let f := fun (w : Y.SlotWord (F E)) h s =>
    A.retainedValue Z σ η U hc D x E w k h s - ∑ i, A.mass Y E w i • hexDensity j C x i h s
  have hh (w : Y.SlotWord (F E)) : Rate (target 3) (f w) := by
    by_cases h : ∀ i, ¬Y.nearTip r (w i)
    · exact hw E hE w h
    exact ⟨0,Eventually.of_forall fun t s _ => by
      simp [f,A.retainedValue_zero h,A.mass_zero h]⟩
  obtain ⟨B,hB⟩ := Rate.sum Finset.univ f (fun w _ => hh w)
  refine ⟨B,?_⟩
  filter_upwards [hB] with h hb s hs
  have he := hb s hs
  simp only [f,Finset.sum_sub_distrib,retainedValue,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter] at he
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i w =>
    A.mass Y E w i • hexDensity j C x i h s)]
  exact he

theorem WordRates.truncated (hP : P.t < 1) (hε : 4 * Y.ε ≤ r)
    (hk : target 3 ≤ k) (hw : A.WordRates Z σ η U hc D x k) :
    Y.TruncatedComparison (Hexagon.Physical.family (trials_pos j)) r F Z σ η U hc D x := by
  let M := Hexagon.Physical.family (trials_pos j)
  let a := fun E i => ∑ w, A.mass Y E w i
  let f E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E),
    Y.truncatedLeading 3 U Z (adjusted M hc) D x (F E) w k h s
  let g E h s := ∑ i, a E i • hexDensity j C x i h s
  have hh : Rate (target 3) (fun h s =>
      (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * f E h s) -
      ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * g E h s) := by
    simp_rw [←Finset.sum_sub_distrib,←mul_sub]
    exact Rate.sum _ _ fun S hS => Rate.sum _ _ fun E hE => constant_rate
      (hw.schedule E (CornerCutoff.erased_isolated hS hE)) _
  obtain ⟨B,hB⟩ := hh
  refine ⟨k,hk,B,?_⟩
  filter_upwards [hB] with h ht s hs
  have he := ht s hs
  unfold g at he
  rw [signed_densities a (A.multiplicity hP hε) (fun i => hexDensity j C x i h s)] at he
  exact he

end HexSamples
end Polygon.Transfer.NormalForm.Sectors

