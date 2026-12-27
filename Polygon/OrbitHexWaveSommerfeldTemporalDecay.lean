import Polygon.OrbitHexWaveSommerfeldTemporalPulse

/-! Arbitrary moments of the time displacement. Costs are uniform
in the centre of the slab and in all physical spatial variables. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open CornerRate.Angle.Sommerfeld
open scoped FourierTransform SchwartzMap

variable (W : Slab) {C : Cutoff} (hc : Away C)

lemma transform_bound (f : 𝓢(ℝ,ℂ)) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → ∀ t u : ℝ,
      |u-t|^j * ‖f ((u-t)/(2*π*h))‖ ≤ M * h^j := by
  let B := SchwartzMap.seminorm ℝ j 0 f
  have hB : 0 ≤ B := apply_nonneg _ _
  refine ⟨B * (2*π)^j,by positivity,fun h hh t u => ?_⟩
  have hu := f.norm_pow_mul_le_seminorm ℝ j ((u-t)/(2*π*h))
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*π*h),div_pow,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
  rw [mul_assoc B,← mul_pow]
  exact hu

lemma cutoff_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioc W.lo W.hi,
      ‖deriv W.χ u‖ + ‖W.χ u‖ ≤ M * testing 1 u := by
  have ht : Continuous (testing 1) := by unfold testing;fun_prop
  have hp (u) (hu : u ∈ Icc W.lo W.hi) : 0 < testing 1 u := by
    have hu' := W.pos.trans_le hu.1
    unfold testing;positivity
  have hc : ContinuousOn (fun u => (‖deriv W.χ u‖+‖W.χ u‖) / testing 1 u) (Icc W.lo W.hi) :=
    ((W.smooth.continuous_deriv (by simp)).norm.add W.smooth.continuous.norm).continuousOn.div
      ht.continuousOn (fun u hu => (hp u hu).ne')
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 0 M,le_max_left _ _,fun u hu => ?_⟩
  rw [← div_le_iff₀ (hp _ (Ioc_subset_Icc_self hu))]
  exact (le_trans (le_abs_self _) (hM _ (Ioc_subset_Icc_self hu))).trans (le_max_right _ _)

lemma pulse_decay (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t : ℝ, ∀ u ∈ Ioc W.lo W.hi,
      |u-t|^j * ‖pulse W hc h t u‖ ≤ M*h^j/h * testing 1 u := by
  obtain ⟨A,hA,ha⟩ := transform_bound (signal hc) j
  obtain ⟨B,hB,hb⟩ := transform_bound (𝓕⁻ (moment hc)) j
  obtain ⟨M,hM,hm⟩ := cutoff_bound W
  refine ⟨(A+B)*M,by positivity,fun h hh hu t u hU => ?_⟩
  rw [pulse,norm_neg]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,norm_mul,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg hh.le,mul_left_comm (|u-t|^j) ‖deriv W.χ u‖,
    mul_left_comm (|u-t|^j) (‖W.χ u‖/h)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (ha h hh t u) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hb h hh t u) (by positivity))).trans ?_
  have h₁ : A*h^j ≤ (A+B)*h^j/h :=
    le_div_iff₀ hh |>.mpr ((mul_le_of_le_one_right (by positivity) hu).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)))
  have h₂ : B*h^j/h ≤ (A+B)*h^j/h := by gcongr; exact le_add_of_nonneg_left hA
  rw [show ‖W.χ u‖ / h * (B*h^j) = ‖W.χ u‖ * (B*h^j/h) by ring]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (hm u hU) (by positivity : 0 ≤ (A+B)*h^j/h)).trans_eq ?_
  ring

end Polygon.Hexagon.Packet.Spectral.Temporal
