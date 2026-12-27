import Polygon.OrbitRoutePromptFrequency

/-! # Frequency-integrated bounds for arbitrary physical sectors -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology Set MeasureTheory Hexagon.Packet Hexagon.Packet.Spectral
open CornerRate.Angle.Sommerfeld (cauchy)
variable {C : Cutoff} {W : Slab} {T d : ℝ} {V : Bool → Set Rays}

theorem frequency_peak (hc : Away C) {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ h : ℝ, 0 < h → ∀ u : ℝ, ∀ a : ℂ, ‖a‖ ≤ A →
      ∀ F : ℝ → ℂ, Integrable (fun p => (C.chi 3 p : ℂ) * F p) →
        (∀ p : ℝ, |p/h| * ‖F p - phase (p/h*u) * a‖ ≤ M) →
        ‖(2*π*h)⁻¹ • (∫ p, (C.chi 3 p : ℂ) * F p)‖ ≤ R * (1 + cauchy h u) := by
  obtain ⟨B,hB,hb⟩ := cutoff_cauchy hc
  obtain ⟨b,hb',hC⟩ := hc
  let N := ∫ p, |C.chi 3 p|
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  let R := (N * (M/b) + B*A + 1)/(2*π)
  refine ⟨R,by unfold R;positivity,fun h hh u a ha F hi he => ?_⟩
  have hv := frequency_error hi u hh hb' hC he
  have ht := (norm_le_norm_sub_add (∫ p, (C.chi 3 p : ℂ) * F p) (cutoffPhase C (u/h) * a))
  rw [norm_mul] at ht
  have hk : 0 ≤ cauchy h u := by unfold CornerRate.Angle.Sommerfeld.cauchy;positivity
  have hd := ht.trans (add_le_add hv (mul_le_mul (hb h hh u) ha (norm_nonneg _) (by positivity)))
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π*h)⁻¹),inv_mul_le_iff₀ (by positivity)]
  refine hd.trans ?_
  change N * (M/b*h) + B*h*cauchy h u*A ≤ _
  rw [show 2*π*h*(R*(1+cauchy h u)) = (N * (M/b) + B*A + 1)*h*(1+cauchy h u) by
    unfold R;field_simp]
  exact le_of_sub_nonneg (by
    ring_nf
    positivity)

theorem strict_wave (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo) (hc : Away C) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ ∈ Ioo (0:ℝ) π, ∀ x y : Plane,
      (∀ b, physicalRays δ x y b ∈ V b) → ∀ h : ℝ, 0 < h → ∀ t : ℝ,
      ‖Region.waveKernel W C h t δ id x y‖ ≤ R * (1 + cauchy h (‖x‖+‖y‖-t)) := by
  obtain ⟨A,hA,ha⟩ := (H false).initial_bound W
  obtain ⟨B,hB,hb⟩ := (H true).initial_bound W
  obtain ⟨L,hL,hl⟩ := (H false).lagged hw
  obtain ⟨M,hM,hm⟩ := (H true).lagged hw
  obtain ⟨R,hR,hr⟩ := frequency_peak hc (add_nonneg hA hB) (add_nonneg hL hM)
  refine ⟨R,hR,fun δ hd x y hv h hh t => ?_⟩
  by_cases hs : x ∈ CornerRate.Sector.cone δ ∧ y ∈ CornerRate.Sector.cone δ
  · let a b := W.initial (physicalRays δ x y b)
    refine hr h hh (‖x‖+‖y‖-t) (a false-a true)
      ((norm_sub_le _ _).trans (add_le_add (ha _ (hv false)) (hb _ (hv true))))
      (fun p => (W.test h p t).weakKernel δ x y)
      (((Region.waveDensity_data W C h t hd measurable_id).choose_spec x y).1) ?_
    intro p
    rw [CornerRate.Sector.Test.weak_pair_split _ hd hs.1 hs.2,mul_sub,sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (hl _ (hv false) h p t) (hm _ (hv true) h p t)
  simp only [Region.waveKernel,Region.waveDensity,id_eq,CornerRate.Sector.Test.weakKernel,
    CornerRate.Sector.Test.field,CornerRate.Sector.retardedPair,if_neg hs,
    Complex.ofReal_zero,mul_zero,integral_zero,smul_zero,norm_zero]
  unfold CornerRate.Angle.Sommerfeld.cauchy
  positivity

end Polygon.Transfer.NormalForm.Cone.Slab
