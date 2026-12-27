import Polygon.OrbitWordParamConeGainCenter
import Polygon.OrbitWordParamConeGainPulse

/-! # Square-root gain from the radial integration, uniformly in the sampled time -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Spectral
variable (W : Slab) {C : Cutoff} {D : ℝ}

open Angle.Sommerfeld
open Sector.Radial

private lemma gap_majorant {u v X Y M B : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hh : 0 < h) (hx : 0 ≤ X)
    (h0 : X ≤ M) (h1 : |Y/h| * X ≤ B)
    (he : a*(u-v)^2 ≤ b*|Y|) :
    X ≤ (M + b/a * B) * (√h/4) * Angle.Sommerfeld.cauchy (√h) (u-v) := by
  have hp := sqrt_pos.mpr hh
  have hf : ((√h)⁻¹ * (u-v))^2 ≤ b/a * |Y/h| := by
    rw [mul_pow,inv_pow,sq_sqrt hh.le,abs_div,abs_of_pos hh]
    field_simp
    nlinarith
  have hi : (1+((√h)⁻¹ * (u-v))^2)*X ≤ M + b/a*B := by
    rw [add_mul,one_mul]
    refine add_le_add h0 ((mul_le_mul_of_nonneg_right hf hx).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold Angle.Sommerfeld.cauchy
  rw [← mul_assoc,mul_assoc (M+_),show √h/4*(4/√h) = 1 by field_simp,mul_one,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact hi

lemma testedPlane_meas (hc : Away C) (r s h T : ℝ) :
    Measurable (fun u => W.testedPlane C (length r s u) h T) := by
  have hf : Measurable (fun z : ℝ × ℝ => (C.chi 3 z.2:ℂ) * (√h:ℂ) *
      W.planar (length r s z.1) h z.2 T) :=
    ((Complex.continuous_ofReal.measurable.comp ((smooth_chi hc).continuous.measurable.comp measurable_snd)).mul_const _).mul
      (W.planar_meas ((length_cont r s).measurable.comp measurable_fst) measurable_snd h T)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

/-- Any bounded angular amplitude, including oscillatory multipliers, can be
inserted. The gain is uniform all the way through the endpoint time r+s. -/
theorem testedPlane_gain (hc : Away C) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ r ≥ a, ∀ s ≥ a, ∀ T : ℝ,
      ∀ (f : ℝ → ℂ) (B : ℝ), 0 ≤ B → Measurable f →
        (∀ u > 0, ‖f u‖ ≤ B) →
        IntegrableOn (fun u => f u * W.testedPlane C (length r s u) h T) (Ioi 0) ∧
        (∫ u in Ioi (0:ℝ), ‖f u * W.testedPlane C (length r s u) h T‖) ≤ B*M*√h := by
  obtain ⟨X,hX,hx⟩ := W.testedPlane_tail hc ha 0
  obtain ⟨Y,hY,hy⟩ := W.testedPlane_tail hc ha 1
  simp only [pow_zero,one_mul] at hx
  simp only [pow_one] at hy
  have hw := W.pos.trans_le W.ordered
  let A := X + 8*W.hi/a^2 * Y
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A*π,by positivity,fun h hh r hr s hs T f B hB hf hb => ?_⟩
  obtain ⟨v,_,hv⟩ := center ha hr hs W.hi T
  have hp := sqrt_pos.mpr hh.1
  let g := fun u => B * (A * (√h/4)) * Angle.Sommerfeld.cauchy (√h) (u-v)
  have hg : Integrable g := ((cauchy_int hp).comp_sub_right v).const_mul _
  have hg' (u : ℝ) : 0 ≤ g u := by unfold g Angle.Sommerfeld.cauchy; positivity

  let F := fun u => f u * W.testedPlane C (length r s u) h T
  have he : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖F u‖ ≤ g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    by_cases hd : W.hi ≤ length r s u
    · simpa [F,W.testedPlane_zero C hd] using hg' u
    have hz : a ≤ length r s u :=
      (show a ≤ r+s by linarith).trans (length_ge (ha.trans_le hr) (ha.trans_le hs) u)
    rw [show g u = B * (A * (√h/4) * Angle.Sommerfeld.cauchy (√h) (u-v)) by unfold g; ring]
    unfold F
    rw [norm_mul]
    refine mul_le_mul (hb u hu) ?_ (norm_nonneg _) hB
    exact gap_majorant (by positivity : 0 < a^2) (by positivity : 0 ≤ 8*W.hi) hh.1
      (norm_nonneg _) (hx h hh _ hz T) (hy h hh _ hz T) (hv u hu.le (le_of_not_ge hd))
  have hF : IntegrableOn F (Ioi 0) :=
    hg.integrableOn.mono' (hf.mul (W.testedPlane_meas hc r s h T)).aestronglyMeasurable he
  refine ⟨hF, (integral_mono_ae hF.norm hg.integrableOn he).trans ?_⟩
  refine (setIntegral_le_integral hg (Eventually.of_forall hg')).trans ?_
  dsimp [g]
  rw [integral_const_mul,integral_sub_right_eq_self,cauchy_mass hp]
  exact le_of_eq (by ring)

end Slab


end Polygon.Transfer.NormalForm.Cone
