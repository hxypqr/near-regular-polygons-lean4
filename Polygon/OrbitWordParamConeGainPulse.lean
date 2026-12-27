import Polygon.OrbitWordParamConeGainBand
import Polygon.OrbitWordParamConeSlotPlane

/-! # Uniform Fourier tails for the semiclassically normalized plane kernel -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Spectral
variable (W : Slab) {C : Cutoff} {D : ℝ}

open Angle.Sommerfeld

/-- The frequency integral includes the square-root symbol normalization. -/
def testedPlane (C : Cutoff) (D h T : ℝ) : ℂ :=
  ∫ p, (C.chi 3 p : ℂ) * (√h : ℂ) * W.planar D h p T

lemma testedPlane_zero (C : Cutoff) (hd : W.hi ≤ D) (h T : ℝ) :
    W.testedPlane C D h T = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with p
  have hz : W.planar D h p T = 0 :=
    action_later (W.test h p T) hd (direct D)
  simp only [hz,mul_zero,Pi.zero_apply]

lemma integral_iterated (U : Slab) {F : ℝ → ℂ}
    (hf : ∀ p ∈ Icc U.lo U.hi, ContDiffAt ℝ ∞ F p)
    (hl : F =ᶠ[𝓝 U.lo] fun _ => 0) (hr : F =ᶠ[𝓝 U.hi] fun _ => 0)
    (q T : ℝ) (j : ℕ) :
    |q|^j * ‖U.integral F q T‖ = ‖U.integral (iteratedDeriv j F) q T‖ := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    have hd : ∀ p ∈ Icc U.lo U.hi, ContDiffAt ℝ ∞ (deriv F) p := by
      intro p hp
      exact ((hf p hp).fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
        (contDiffAt_const (c:=(1:ℝ)))
    have he {x : ℝ} (hh : F =ᶠ[𝓝 x] fun _ => 0) :
        deriv F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hh] with p hp
      change F =ᶠ[𝓝 p] fun _ => 0 at hp
      rw [hp.deriv_eq]
      simp
    rw [pow_succ,mul_assoc,U.integral_deriv hf hl.eq_of_nhds hr.eq_of_nhds,
      iteratedDeriv_succ',ih hd (he hl) (he hr)]

lemma normalized_smooth (U : Slab) (h p : ℝ) (hd : 0 < D) :
    ContDiffAt ℝ ∞ (U.χ * W.semiAmplitude h D) p :=
  U.smooth.contDiffAt.mul ((W.semi_smooth h (z:=(D,p)) hd).comp p
    (contDiffAt_const.prodMk contDiffAt_id))

lemma normalized_bound (U : Slab) (ha : 0 < a) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ D ∈ Icc a W.hi, ∀ p ∈ Icc U.lo U.hi,
      ‖iteratedDeriv j (U.χ * W.semiAmplitude h D) p‖ ≤ M := by
  choose A hA hA' using fun k => W.semi_symbol ha W.hi U.pos U.hi 0 k
  choose B hB using fun k => (isCompact_Icc (a:=U.lo) (b:=U.hi)).exists_bound_of_continuousOn
    (U.smooth.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*max 0 (B i)*A (j-i),
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hA _), ?_⟩
  intro h hh D hd p hp
  have hg : ContDiffAt ℝ ∞ (W.semiAmplitude h D) p :=
    (W.semi_smooth h (z:=(D,p)) (ha.trans_le hd.1)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  rw [iteratedDeriv_mul (n:=j) (U.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  have hep := abs_of_pos (U.pos.trans_le hp.1)
  have hg' := hA' (j-i) h hh D hd p (hep.symm ▸ hp.1) (hep.symm ▸ hp.2)
  simp only [iteratedDeriv_zero] at hg'
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hB i p hp).trans (le_max_right ..))
    (by positivity)) hg' (by positivity) (by positivity)

theorem testedPlane_tail (hc : Away C) (ha : 0 < a) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ D ≥ a, ∀ T : ℝ,
      |(D-T)/h|^j * ‖W.testedPlane C D h T‖ ≤ M := by
  obtain ⟨U,hU,hs⟩ := frequency_slab hc
  obtain ⟨M,hM,hb⟩ := W.normalized_bound U ha j
  refine ⟨M * |U.hi-U.lo|,by positivity,fun h hh D hd T => ?_⟩
  by_cases hD : W.hi ≤ D
  · rw [W.testedPlane_zero C hD,norm_zero,mul_zero]
    positivity
  let F := U.χ * W.semiAmplitude h D
  have he : W.testedPlane C D h T = U.integral F ((D-T)/h) 0 := by
    unfold testedPlane integral
    rw [intervalIntegral.integral_of_le U.ordered,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc U.lo U.hi)]
    · apply integral_congr_ae
      filter_upwards with p
      simp only [F,Pi.mul_apply,hU,semiAmplitude,W.planar_phase,
        show (D-T)/h*(p-0)=p/h*(D-T) by ring]
      ring
    · intro p hp
      have hz : U.χ p = 0 := Classical.byContradiction fun hn => hp (hs hn)
      simp only [hU] at hz
      rw [hz,zero_mul,zero_mul]
  have hz {x : ℝ} (hx : U.χ =ᶠ[𝓝 x] fun _ => 0) : F =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hx] with p hp
    simp [F,hp]
  rw [he,U.integral_iterated (fun p _ => W.normalized_smooth U h p (ha.trans_le hd))
    (hz U.left) (hz U.right)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro p hp
  rw [norm_mul,norm_phase,mul_one]
  exact hb h hh D ⟨hd,(not_le.mp hD).le⟩ p
    (by simpa only [uIcc_of_le U.ordered] using uIoc_subset_uIcc hp)

end Slab


end Polygon.Transfer.NormalForm.Cone
