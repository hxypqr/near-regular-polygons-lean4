import Polygon.OrbitHexWaveSommerfeldRadialWeight

/-! Localizing the radial integral.
The moving indicator is removed before differentiating, requiring invariance of the
domain only on rays on which the amplitude can be nonzero. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Plane → E} {r : ℝ}

open Metric

def point (c y : Plane) (u : ℝ) : Plane := c + exp u • (y-c)

lemma back (c y : Plane) (u : ℝ) : point c (point c y u) (-u) = y := by
  unfold point
  rw [add_sub_cancel_left,exp_neg,inv_smul_smul₀ (exp_pos u).ne',add_sub_cancel]

lemma patch (c₀ y₀ : Plane) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ closedBall c₀ δ, ∀ u ∈ Icc (-δ) δ, ∀ y : Plane,
      point c y u ∈ closedBall y₀ δ → y ∈ closedBall y₀ d := by
  have hc : Continuous (fun a : ℝ × Plane × Plane => point a.2.1 a.2.2 a.1) := by
    unfold point
    fun_prop
  have hm := hc.tendsto (0,c₀,y₀)
  have h₀ : point c₀ y₀ 0 = y₀ := by simp [point]
  simp only [h₀] at hm
  obtain ⟨δ,hδ,he⟩ := nhds_basis_closedBall.mem_iff.mp (hm (closedBall_mem_nhds _ hd))
  refine ⟨δ,hδ,fun c hcc u hu y hy => ?_⟩
  rw [← back c y u]
  apply he (a:=(-u,c,point c y u))
  simp only [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero,abs_neg]
  exact ⟨abs_le.mpr hu,hcc,hy⟩

theorem bound {c : Plane} (hr : 0 < r) {U A : Set Plane} (hU : MeasurableSet U)
    (hf : IntegrableOn f U) (hA : volume A < ⊤)
    (hs : ∀ y u, u ∈ Icc (-r) r → f (point c y u) ≠ 0 →
      y ∈ A ∧ (point c y u ∈ U ↔ y ∈ U))
    {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ y ∈ A, y ∈ U → ‖∫ u in Icc (-r) r,
        (weight hr u * (exp u)^2) • f (point c y u)‖ ≤ B) :
    ‖∫ y in U, f y‖ ≤ B * volume.real A := by
  rw [← integral_indicator hU,smooth_average c hr (hf.integrable_indicator hU)]
  let g (y : Plane) (u : ℝ) := (weight hr u * (exp u)^2) • U.indicator f (point c y u)
  have hz (y : Plane) (hy : ¬(y ∈ A ∧ y ∈ U)) :
      (∫ u in Icc (-r) r, g y u) = 0 := by
    rw [← integral_zero (μ:=volume.restrict (Icc (-r) r)) (G:=E)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    unfold g
    by_cases hp : point c y u ∈ U
    · rw [indicator_of_mem hp]
      by_cases h : f (point c y u) = 0
      · rw [h,smul_zero]
      exact (hy ⟨(hs y u hu h).1,(hs y u hu h).2.mp hp⟩).elim
    rw [indicator_of_notMem hp,smul_zero]
  change ‖∫ y, ∫ u in Icc (-r) r, g y u‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=A)
    (fun y hy => hz y fun h => hy h.1)]
  apply norm_setIntegral_le_of_norm_le_const hA
  intro y hy
  by_cases hu : y ∈ U
  · refine le_trans (le_of_eq (congrArg norm ?_)) (he y hy hu)
    apply setIntegral_congr_fun measurableSet_Icc
    intro u h
    unfold g
    by_cases hp : point c y u ∈ U
    · rw [indicator_of_mem hp]
    have h₀ : f (point c y u) = 0 := by
      by_contra hn
      exact hp ((hs y u h hn).2.mpr hu)
    simp only [indicator_of_notMem hp,h₀]
  rw [hz y (fun h => hu h.2),norm_zero]
  exact hB

end Polygon.Transfer.NormalForm.Sectors.Radial

