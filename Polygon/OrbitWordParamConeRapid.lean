import Polygon.OrbitWordParamConeGateTest

/-! # Arbitrary-order nonstationary bounds on a compact time slab -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

namespace Slab
variable (W : Slab)
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}

def integral (F : ℝ → ℂ) (q T : ℝ) :=
  ∫ t in W.lo..W.hi, F t * phase (q*(t-T))

lemma integral_deriv {F : ℝ → ℂ}
    (hF : ∀ t ∈ Icc W.lo W.hi, ContDiffAt ℝ ∞ F t)
    (h₀ : F W.lo = 0) (h₁ : F W.hi = 0) (q T : ℝ) :
    |q| * ‖W.integral F q T‖ = ‖W.integral (deriv F) q T‖ := by
  have hf (t : ℝ) (ht : t ∈ uIcc W.lo W.hi) : ContDiffAt ℝ ∞ F t :=
    hF t (by rwa [uIcc_of_le W.ordered] at ht)
  have hc : ContinuousOn (deriv F) (uIcc W.lo W.hi) :=
    fun t ht => (((hf t ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  let w (t : ℝ) := phase (q*(t-T))
  let z := (q:ℂ) * Complex.I
  have hp : Continuous w := by unfold w phase;fun_prop
  have hw (t : ℝ) : HasDerivAt w (z * w t) t := by
    have he := ((((hasDerivAt_id' t).sub_const T).const_mul q).ofReal_comp.mul_const Complex.I).cexp
    convert he using 1 <;> first | rfl | (simp [w,z,phase]; ring)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => ((hf t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t _ => hw t) hc.intervalIntegrable ((continuous_const.mul hp).intervalIntegrable _ _)
  have he : (∫ t in W.lo..W.hi, F t * (z * w t)) = z * W.integral F q T := by
    unfold integral
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
  have hz : ‖z‖ = |q| := by simp [z]
  rw [← hz,← norm_mul,← he,h,h₀,h₁,zero_mul,zero_mul,sub_zero,zero_sub,norm_neg]
  rfl

lemma rapid (hS : IsCompact S) {A : Z → ℝ → ℂ}
    (ha : ∀ z ∈ S ×ˢ Icc W.lo W.hi, ContDiffAt ℝ ∞ (Function.uncurry A) z)
    (hl : ∀ z ∈ S, A z =ᶠ[𝓝 W.lo] fun _ => 0)
    (hr : ∀ z ∈ S, A z =ᶠ[𝓝 W.hi] fun _ => 0)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ q T : ℝ, |q|^j * ‖W.integral (A z) q T‖ ≤ C := by
  induction j generalizing A with
  | zero =>
    have hc : ContinuousOn (Function.uncurry A) (S ×ˢ Icc W.lo W.hi) :=
      fun z hz => (ha z hz).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hc
    refine ⟨max 0 B * |W.hi-W.lo|,by positivity,fun z hz q T => ?_⟩
    rw [pow_zero,one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [norm_mul,norm_phase,mul_one]
    exact (hB (z,t) ⟨hz,by simpa only [uIcc_of_le W.ordered] using uIoc_subset_uIcc ht⟩).trans
      (le_max_right ..)
  | succ j ih =>
    let A' := fun z => deriv (A z)
    have ha' : ∀ z ∈ S ×ˢ Icc W.lo W.hi, ContDiffAt ℝ ∞ (Function.uncurry A') z :=
      fun z hz => partial_smooth (ha z hz)
    have he {x : ℝ} {z : Z} (hh : A z =ᶠ[𝓝 x] fun _ => 0) :
        A' z =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hh] with t ht
      change deriv (A z) t = 0
      change A z =ᶠ[𝓝 t] fun _ => 0 at ht
      rw [ht.deriv_eq]
      simp
    obtain ⟨C,hC,h⟩ := ih ha' (fun z hz => he (hl z hz)) (fun z hz => he (hr z hz))
    refine ⟨C,hC,fun z hz q T => ?_⟩
    have hf (t : ℝ) (ht : t ∈ Icc W.lo W.hi) : ContDiffAt ℝ ∞ (A z) t :=
      (ha (z,t) ⟨hz,ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
    rw [pow_succ,mul_assoc,W.integral_deriv hf (hl z hz).eq_of_nhds (hr z hz).eq_of_nhds]
    exact h z hz q T

end Slab

end Polygon.Transfer.NormalForm.Cone
