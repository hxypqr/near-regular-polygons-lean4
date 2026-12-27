import Polygon.OrbitWordParamConeMoving

/-! # Uniform rapid decay of smooth tails with flat endpoints on a parameter subset -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

open Hexagon.Packet.Front
namespace Flat
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}

variable {d : ℝ}

def osc (d : ℝ) (F : ℝ → ℂ) (q T : ℝ) :=
  ∫ t in (0:ℝ)..d, F t * phase (q*(t-T))

lemma osc_deriv (hd : 0 < d) {F : ℝ → ℂ}
    (hF : ∀ t ∈ Icc (0:ℝ) d, ContDiffAt ℝ ∞ F t)
    (h₀ : F (0:ℝ) = 0) (h₁ : F d = 0) (q T : ℝ) :
    |q| * ‖osc d F q T‖ = ‖osc d (deriv F) q T‖ := by
  have hf (t : ℝ) (ht : t ∈ uIcc (0:ℝ) d) : ContDiffAt ℝ ∞ F t :=
    hF t (by rwa [uIcc_of_le hd.le] at ht)
  have hc : ContinuousOn (deriv F) (uIcc (0:ℝ) d) :=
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
  have he : (∫ t in (0:ℝ)..d, F t * (z * w t)) = z * osc d F q T := by
    unfold osc
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
  have hz : ‖z‖ = |q| := by simp [z]
  rw [← hz,← norm_mul,← he,h,h₀,h₁,zero_mul,zero_mul,sub_zero,zero_sub,norm_neg]
  rfl

lemma rapid (hd : 0 < d) (P : Z → Prop) (hS : IsCompact S) {A : Z → ℝ → ℂ}
    (ha : ∀ z ∈ S ×ˢ Icc (0:ℝ) d, ContDiffAt ℝ ∞ (Function.uncurry A) z)
    (hl : ∀ z ∈ S, P z → A z =ᶠ[𝓝 (0:ℝ)] fun _ => 0)
    (hr : ∀ z ∈ S, P z → A z =ᶠ[𝓝 d] fun _ => 0)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, P z → ∀ q : ℝ, |q|^j * ‖osc d (A z) q 0‖ ≤ C := by
  induction j generalizing A with
  | zero =>
    have hc : ContinuousOn (Function.uncurry A) (S ×ˢ Icc (0:ℝ) d) :=
      fun z hz => (ha z hz).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hc
    refine ⟨max 0 B * |d-(0:ℝ)|,by positivity,fun z hz _ q => ?_⟩
    rw [pow_zero,one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [norm_mul,norm_phase,mul_one]
    exact (hB (z,t) ⟨hz,by simpa only [uIcc_of_le hd.le] using uIoc_subset_uIcc ht⟩).trans
      (le_max_right ..)
  | succ j ih =>
    let A' := fun z => deriv (A z)
    have ha' : ∀ z ∈ S ×ˢ Icc (0:ℝ) d, ContDiffAt ℝ ∞ (Function.uncurry A') z :=
      fun z hz => partial_smooth (ha z hz)
    have he {x : ℝ} {z : Z} (hh : A z =ᶠ[𝓝 x] fun _ => 0) :
        A' z =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hh] with t ht
      change deriv (A z) t = 0
      change A z =ᶠ[𝓝 t] fun _ => 0 at ht
      rw [ht.deriv_eq]
      simp
    obtain ⟨C,hC,h⟩ := ih ha' (fun z hz hp => he (hl z hz hp)) (fun z hz hp => he (hr z hz hp))
    refine ⟨C,hC,fun z hz hp q => ?_⟩
    have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) d) : ContDiffAt ℝ ∞ (A z) t :=
      (ha (z,t) ⟨hz,ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
    rw [pow_succ,mul_assoc,osc_deriv hd hf (hl z hz hp).eq_of_nhds (hr z hz hp).eq_of_nhds]
    exact h z hz hp q

end Flat

end Polygon.Transfer.NormalForm.Cone
