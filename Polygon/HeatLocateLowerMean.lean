import Polygon.HeatLocateLowerActive
import Polygon.HeatLocateLowerEnvelope

/-! The normal support of the limit alone controls all cluster values of
the second heat remainder, even when the competitors vary with the time. -/
noncomputable section
namespace Polygon.HeatSample
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion CornerRate
variable {P : ℕ → Body} {K : Body}

namespace Lower
variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} 

variable {s : ℕ → ℝ} {S : Set ℝ}

theorem path_upper (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝[>] 0)) (he : Essential K S)
    {ω : Ω} (hc : IsCompact (L.path ω)) (hf : volume (normalOuter S (L.path ω)) ≠ ⊤)
    (b : ℝ) (hb : volume.real (normalOuter S (L.path ω)) < b) :
    ∀ᶠ i in atTop, residue L (P i) (s i) ω < b := by
  obtain ⟨c,r,R,hr,hR,hi⟩ := common_radii h
  let C := max (2*R/r) (2/r)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2/r) (le_max_right _ _)
  let H := L.path ω
  have h0 : 0 ∈ H := L.origin ω
  have hrH := boxRadius_nonneg H
  have hiH := boxRadius_contains hc
  let A := fun i => contacts (P i) (filled H) (s i)
  have ht := (hs.mono_right nhdsWithin_le_nhds).mul_const (boxRadius H)
  rw [zero_mul] at ht
  have hpos : ∀ᶠ i in atTop, 0 < s i := hs.eventually self_mem_nhdsWithin
  have hret : ∀ᶠ i in atTop, Retains (P i) H (s i) (A i) := by
    filter_upwards [hi,hpos,ht.eventually (gt_mem_nhds (half_pos hr))] with i h₁ h₂ h₃
    exact retains_contacts hc h0 h₂ (small_erode_inside hiH hr h₁.1 h₂ h₃.le)
  have hsmall : ∀ᶠ i in atTop, s i * boxRadius H * C ≤ 1 := by
    have hlim := ht.mul_const C
    rw [zero_mul] at hlim
    exact (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx => hx.le
  have hh : ∀ᶠ i in atTop, Covers C (saturate (A i)) ∧
      residue L (P i) (s i) ω ≤ volume.real (normalOuter (saturate (A i)) H) := by
    filter_upwards [hi,hpos,hsmall] with i h₁ h₂ h₃
    let D := physicalAt planar_measure.planar
      (show Essential (P i) ∅ from fun _ _ => empty_subset _) hr hR h₁.1 h₁.2
    have hu := D.small H hc h0 _ hrH hiH _ h₂ h₃
    refine ⟨hu.1,?_⟩
    rw [residue,deviation,div_le_iff₀' (by positivity)]
    exact hu.2.2
  have hout : ∀ᶠ i in atTop, normalOuter (saturate (A i)) H ⊆ closedBall 0 (C*boxRadius H) :=
    hh.mono fun _ hu => hu.1.enclosure hC hc ⟨_,h0⟩ hrH hiH
  have hu := area_upper (fun _ hx => excluded h hs he hc h0 hret hx) hf hout b hb
  filter_upwards [hh,hu] with i h₁ h₂
  exact h₁.2.trans_lt h₂

theorem mean_upper (h : Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝[>] 0)) (he : Essential K S)
    (F : Fans S) (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (b : ℝ) (hb : (∫ ω, volume.real (normalOuter S (L.path ω)) ∂L.μ) < b) :
    ∀ᶠ i in atTop, corner (P i) (s i) < b := by
  obtain ⟨B,hB,hbnd⟩ := envelope h hc ht
  let V := fun ω => volume.real (normalOuter S (L.path ω))
  let U := fun i => residue L (P i) (s i)
  let g := fun i ω => max (U i ω) (V ω)
  have hV : Integrable V L.μ := F.integrable hc ht
  have hpos : ∀ᶠ i in atTop, 0 < s i := hs.eventually self_mem_nhdsWithin
  have hU : ∀ᶠ i in atTop, Integrable (U i) L.μ :=
    hpos.mono fun i hi => (residue_integral hc ht (P i) hi).1
  have hi : Integrable (fun ω => B ω + ‖V ω‖) L.μ := hB.add hV.norm
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (g i) L.μ :=
    hU.mono fun i hi => hi.aestronglyMeasurable.sup hV.aestronglyMeasurable
  have hbound : ∀ᶠ i in atTop, ∀ᵐ ω ∂L.μ, ‖g i ω‖ ≤ B ω + ‖V ω‖ := by
    filter_upwards [hbnd,hpos] with i hb' hp
    filter_upwards with ω
    have hw : ‖U i ω‖ ≤ B ω := hb' (s i) hp ω
    unfold g
    rcases le_total (U i ω) (V ω) with hu|hu
    · rw [max_eq_right hu]
      exact le_add_of_nonneg_left ((norm_nonneg _).trans hw)
    rw [max_eq_left hu]
    exact hw.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hlim : ∀ᵐ ω ∂L.μ, Tendsto (fun i => g i ω) atTop (𝓝 (V ω)) := by
    have h₀ : ∀ᵐ ω ∂L.μ, ∀ j, 0 < support (L.path ω) (F.angle 0 j) :=
      ae_all_iff.mpr fun j => ht.positive hc _
    filter_upwards [h₀] with ω hω
    have hf : volume (normalOuter S (L.path ω)) ≠ ⊤ := by
      rw [← F.finite_intersection (hc ω)]
      exact ne_top_of_le_ne_top
        ((F.order 0).area_positive (hc ω) ⟨_,L.origin ω⟩ hω).1
          (measure_mono (iInter_subset _ 0))
    apply tendsto_order.2
    constructor
    · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le (le_max_right _ _)
    intro a ha
    exact (path_upper h hs he (hc ω) hf a ha).mono fun i h' => max_lt h' ha
  have htend := tendsto_integral_filter_of_dominated_convergence _ hm hbound hi hlim
  filter_upwards [hpos,hU,hm,hbound,htend.eventually (gt_mem_nhds hb)] with i hp hu hm' hb' hx
  rw [← (residue_integral hc ht (P i) hp).2]
  exact (integral_mono hu (hi.mono' hm' hb') (fun _ => le_max_left _ _)).trans_lt hx

end Lower
end Polygon.HeatSample

