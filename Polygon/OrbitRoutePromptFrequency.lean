import Polygon.OrbitRoutePulseCoefficients
import Polygon.OrbitRoutePrompt
import Polygon.OrbitWordParamConeGainBand

/-! # Cauchy envelope for the strict physical front after frequency integration -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology Set MeasureTheory Hexagon.Packet Hexagon.Packet.Spectral
open CornerRate.Angle.Sommerfeld (cauchy)
open scoped ContDiff
variable {C : Cutoff} {h t : ℝ}

def cutoffPhase (C : Cutoff) (s : ℝ) : ℂ :=
  ∫ p, (C.chi 3 p : ℂ) * phase (s*p)

theorem cutoff_phase (hc : Away C) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |s|^j * ‖cutoffPhase C s‖ ≤ M := by
  obtain ⟨U,hU,hs⟩ := frequency_slab hc
  obtain ⟨M,hM,hm⟩ := U.rapid (isCompact_singleton (x:=(0:ℝ))) (A:=fun _ => U.χ)
    (fun _ _ => (U.smooth.comp (contDiff_snd (E:=ℝ))).contDiffAt)
    (fun _ _ => U.left) (fun _ _ => U.right) j
  refine ⟨M,hM,fun s => ?_⟩
  have he : cutoffPhase C s = U.integral U.χ s 0 := by
    rw [cutoffPhase,integral,intervalIntegral.integral_of_le U.ordered,
      ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc U.lo U.hi)]
    · simp [hU]
    intro p hp
    have hz : U.χ p = 0 := Classical.byContradiction fun hn => hp (hs hn)
    rw [hU] at hz
    simp [hz]
  rw [he]
  exact hm 0 rfl s 0

theorem cutoff_cauchy (hc : Away C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → ∀ u : ℝ,
      ‖cutoffPhase C (u/h)‖ ≤ M * h * cauchy h u := by
  obtain ⟨A,hA,ha⟩ := cutoff_phase hc 0
  obtain ⟨B,hB,hb⟩ := cutoff_phase hc 2
  refine ⟨(A+B)/4,by positivity,fun h hh u => ?_⟩
  have e := ha (u/h)
  have f := hb (u/h)
  rw [pow_zero,one_mul] at e
  rw [sq_abs] at f
  rw [CornerRate.Angle.Sommerfeld.cauchy,inv_mul_eq_div,←mul_assoc,show (A+B)/4*h*(4/h) = A+B by field_simp,
    ←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith

lemma cutoff_integrable (C : Cutoff) (s : ℝ) :
    Integrable fun p => (C.chi 3 p : ℂ) * phase (s*p) := by
  refine (chi_integrable 2 C).abs.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (Region.density_chi_cont C)).mul
      (show Continuous (fun p : ℝ => phase (s*p)) by unfold phase;fun_prop)).aestronglyMeasurable
  filter_upwards with p
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem frequency_error {F : ℝ → ℂ} {a : ℂ} {M : ℝ}
    (hi : Integrable fun p => (C.chi 3 p : ℂ) * F p)
    (u : ℝ) (hh : 0 < h) {b : ℝ} (hb : 0 < b)
    (hC : ∀ p, C.band.weight p ≠ 0 → b ≤ p)
    (he : ∀ p : ℝ, |p/h| * ‖F p - phase (p/h*u) * a‖ ≤ M) :
    ‖(∫ p, (C.chi 3 p : ℂ) * F p) - cutoffPhase C (u/h) * a‖ ≤
      (∫ p, |C.chi 3 p|) * (M/b*h) := by
  rw [cutoffPhase,←integral_mul_const,←integral_sub hi ((cutoff_integrable C _).mul_const a),
    ←integral_mul_const]
  apply norm_integral_le_of_norm_le ((chi_integrable 2 C).abs.mul_const _)
  filter_upwards with p
  rw [mul_assoc,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show u/h*p = p/h*u by ring]
  by_cases hp : C.band.weight p = 0
  · simp [Cutoff.chi,hp]
  have hv := hC p hp
  have hq := he p
  rw [abs_of_pos (div_pos (hb.trans_le hv) hh),div_mul_eq_mul_div,div_le_iff₀ hh] at hq
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_mul_eq_mul_div M b h,le_div_iff₀ hb,mul_comm]
  exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans hq

end Polygon.Transfer.NormalForm.Cone.Slab
