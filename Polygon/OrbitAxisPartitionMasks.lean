import Polygon.OrbitAxisPartition
import Polygon.OrbitHexWaveTrace

/-! # Local chart masks for arbitrary translates of the reference clock -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology Set MeasureTheory
open scoped Classical ContDiff
variable {j q : ℕ}

namespace AxisPartition

def mask (i : Fin q → Fin j) (τ : Fin q → ℝ) (g : Fin j → ℝ → ℝ)
    (f : Fin q → Axis → ℝ) (u : Fin q) (v : Axis) :=
  f u (v+(τ u,0)) * g (i u) (v.1+τ u)

theorem masks (C : Cutoff) (i : Fin q → Fin j) (τ : Fin q → ℝ)
    (g : Fin j → ℝ → ℝ) (hg : ∀ a, Continuous (g a)) (hk : ∀ a, HasCompactSupport (g a))
    (U : Fin q → Set Axis) (hu : ∀ u, IsOpen (U u))
    (hc : ∀ a, ∀ v ∈ tsupport (g a) ×ˢ tsupport C.band.weight, ∃ u, i u = a ∧ v ∈ U u) :
    ∃ f : Fin q → Axis → ℝ, (∀ u, ContDiff ℝ ∞ (f u)) ∧
      (∀ u, HasCompactSupport (f u)) ∧ (∀ u, tsupport (f u) ⊆ U u) ∧
      (∀ u, Continuous (mask i τ g f u)) ∧ (∀ u, HasCompactSupport (mask i τ g f u)) ∧
      (∀ u v, mask i τ g f u v ≠ 0 → v+(τ u,0) ∈ U u) ∧
      ∀ a, ∀ v : Axis, C.band.weight v.2 ≠ 0 →
        (∑ u, if i u = a then mask i τ g f u (v.1-τ u,v.2) else 0) = g a v.1 := by
  obtain ⟨f,hs,hb,ht,he⟩ := labelled _ (fun a => IsCompact.prod (hk a) C.band.compact)
    i U hu hc
  refine ⟨f,hs,hb,ht,fun u => ?_,fun u => ?_,?_,?_⟩
  · exact ((hs u).continuous.comp (continuous_id.add continuous_const)).mul
      ((hg _).comp (continuous_fst.add continuous_const))
  · exact ((hb u).comp_homeomorph (Homeomorph.addRight (τ u,0))).mul_right
  · intro u v hv
    apply ht
    apply subset_tsupport
    exact left_ne_zero_of_mul hv
  intro a v hv
  have h (u) : (if i u = a then mask i τ g f u (v.1-τ u,v.2) else 0) =
      (if i u = a then f u v else 0) * g a v.1 := by
    have hv' : (v.1-τ u,v.2) + (τ u,(0:ℝ)) = v := by ext <;> simp
    by_cases h : i u = a <;> simp [h,mask,hv']
  simp_rw [h]
  rw [← Finset.sum_mul]
  by_cases hz : g a v.1 = 0
  · rw [hz,mul_zero]
  rw [he a v ⟨subset_tsupport _ hz,subset_tsupport _ hv⟩,one_mul]

lemma clock_continuous {l L : ℝ} {g : ℝ → ℝ} (h : ContinuousOn g (Icc l L))
    (h₀ : g l = 0) (hL : g L = 0) : Continuous ((Icc l L).indicator g) := by
  have he : ∀ t ∈ frontier (Icc l L), g t = 0 := by
    intro t ht
    rw [frontier,isClosed_Icc.closure_eq,interior_Icc] at ht
    by_cases h₁ : t = l
    · exact h₁ ▸ h₀
    by_cases h₂ : t = L
    · exact h₂ ▸ hL
    exact (ht.2 ⟨lt_of_le_of_ne ht.1.1 (Ne.symm h₁), lt_of_le_of_ne ht.1.2 h₂⟩).elim
  have hc : Continuous ((Icc l L).piecewise g (fun _ => 0)) :=
    continuous_piecewise he (by rwa [isClosed_Icc.closure_eq]) continuousOn_const
  convert hc using 1
  ext t
  by_cases ht : t ∈ Icc l L <;> simp [ht]

lemma clock_compact {l L : ℝ} (g : ℝ → ℝ) : HasCompactSupport ((Icc l L).indicator g) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ ht => Classical.byContradiction fun he => ht (indicator_of_notMem he _)) isClosed_Icc)

end AxisPartition
end Polygon.Transfer.NormalForm.Sectors.Mobile
end

/-! # A smooth clock cutoff with no artificial boundary at the origin

Two adjacent lifts of the fundamental interval are weighted by
complementary smooth transitions. A nonzero value where the clock
wraps is allowed. The integral is exactly one original period. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile.AxisPartition
open Real Filter Topology Set MeasureTheory
open scoped Classical ContDiff
variable {L : ℝ} {g : ℝ → ℝ}

def splice (L : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  if t < 0 then smoothTransition ((t+L)/L) * g (t+L)
  else (1 - smoothTransition (t/L)) * g t

def wrap (L : ℝ) (g : ℝ → ℝ) := (Icc (-L) L).indicator (splice L g)

lemma splice_left (hL : 0 < L) (he : g L = g 0) {t : ℝ} (ht : t ≤ 0) :
    splice L g t = smoothTransition ((t+L)/L) * g (t+L) := by
  rcases ht.eq_or_lt with rfl|h
  · simp [splice,hL.ne',he]
  exact if_pos h

lemma splice_right {t : ℝ} (ht : 0 ≤ t) :
    splice L g t = (1 - smoothTransition (t/L)) * g t := if_neg ht.not_gt

lemma wrap_continuous (hL : 0 < L) (h : ContinuousOn g (Icc 0 L)) (he : g L = g 0) :
    Continuous (wrap L g) := by
  apply clock_continuous
  · have hm : ContinuousOn (splice L g) (Icc (-L) 0) := by
      refine ContinuousOn.congr
        (((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).continuous.comp
          (show Continuous (fun t : ℝ => (t+L)/L) by fun_prop)).continuousOn.mul
          (h.comp (f:=fun t => t+L) (by fun_prop) ?_)) (fun t ht => splice_left hL he ht.2)
      intro t ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hp : ContinuousOn (splice L g) (Icc 0 L) := by
      exact ContinuousOn.congr
        ((continuous_const.sub ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).continuous.comp
          (show Continuous (fun t : ℝ => t/L) by fun_prop))).continuousOn.mul h)
        (fun t ht => splice_right ht.1)
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hL.le) hL.le]
    exact hm.union_of_isClosed hp isClosed_Icc isClosed_Icc
  · rw [splice_left hL he (neg_nonpos.mpr hL.le)]
    simp
  rw [splice_right hL.le]
  simp [hL.ne']

lemma wrap_compact (L : ℝ) (g : ℝ → ℝ) : HasCompactSupport (wrap L g) := clock_compact _

theorem wrap_integral (hL : 0 < L) (h : ContinuousOn g (Icc 0 L)) (he : g L = g 0) :
    (∫ t, wrap L g t) = ∫ t in Icc 0 L, g t := by
  have h₀ := neg_nonpos.mpr hL.le
  have hm := wrap_continuous hL h he
  have ha {t : ℝ} (ht : t ∈ Icc (0:ℝ) L) : wrap L g (t-L) + wrap L g t = g t := by
    have hl : t-L ∈ Icc (-L) L := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hr : t ∈ Icc (-L) L := ⟨by linarith [ht.1],ht.2⟩
    rw [wrap,indicator_of_mem hl,indicator_of_mem hr,splice_left hL he (by linarith [ht.2]),
      splice_right ht.1,sub_add_cancel]
    ring
  have hi := hm.intervalIntegrable (μ:=volume) (-L) 0
  have hj := hm.intervalIntegrable (μ:=volume) 0 L
  have hw : (∫ t, wrap L g t) = ∫ t in (-L)..L, wrap L g t := by
    rw [intervalIntegral.integral_of_le (h₀.trans hL.le),← integral_Icc_eq_integral_Ioc,
      wrap,integral_indicator measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => (indicator_of_mem ht _).symm
  rw [hw,← intervalIntegral.integral_add_adjacent_intervals hi hj,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hL.le]
  have he' := intervalIntegral.integral_comp_sub_right (a:=0) (b:=L) (wrap L g) L
  rw [zero_sub,sub_self] at he'
  rw [←he',← intervalIntegral.integral_add
    ((show Continuous (fun t => wrap L g (t-L)) from hm.comp
      (continuous_id.sub continuous_const)).intervalIntegrable 0 L) hj]
  exact intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact fun t ht => ha ht)

end Polygon.Transfer.NormalForm.Sectors.Mobile.AxisPartition
end
