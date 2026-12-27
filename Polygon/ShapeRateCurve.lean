import Polygon.OrbitTransferTail

/-! # Taylor coefficients along analytic parameter curves

An ordered decomposition of order `j` has at most `j` blocks. Thus
truncating the outer power series at order `k` preserves every coefficient
through order `k` after composition with a curve through the origin. -/

noncomputable section
namespace Polygon.ShapeRate
open Finset

private lemma coeff_series {g : ℝ → ℝ} {Q : FormalMultilinearSeries ℝ ℝ ℝ}
    (hg : HasFPowerSeriesAt g Q 0) (j : ℕ) :
    Wave.coeff g j = Q j (fun _ => 1) := by
  have hd : ContDiffAt ℝ (j : ℕ) g 0 := hg.analyticAt.contDiffAt
  have he := congrArg (fun W : FormalMultilinearSeries ℝ ℝ ℝ => W.coeff j)
    (hg.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hg)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at he
  rw [Wave.coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    hd (Set.left_mem_Icc.mpr zero_le_one)]
  exact he

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Restriction to an analytic arc preserves equality of Taylor polynomials
through the truncation order. -/
theorem coeff_curve_jet_of_le {f : V → ℝ} {p : ℝ → V}
    (hf : AnalyticAt ℝ f 0) (hp : AnalyticAt ℝ p 0)
    (hp0 : p 0 = 0) {j k : ℕ} (hj : j ≤ k) :
    Wave.coeff (f ∘ p) j = Wave.coeff (Wave.jet k f ∘ p) j := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hp
  let T : FormalMultilinearSeries ℝ V ℝ := fun i => if i ≤ k then P i else 0
  have ht : HasFiniteFPowerSeriesAt (Wave.jet k f) T 0 (k+1) := by
    refine ⟨⊤,HasFiniteFPowerSeriesOnBall.mk' ?_ ENNReal.zero_lt_top ?_⟩
    · intro i hi
      exact if_neg (by omega)
    intro x _
    rw [zero_add,Transfer.jet_eq hP,OrbitFactor.jet]
    exact sum_congr rfl fun i hi => by
      simp only [T,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h₁ : HasFPowerSeriesAt f P (p 0) := hp0.symm ▸ hP
  have h₂ : HasFPowerSeriesAt (Wave.jet k f) T (p 0) := hp0.symm ▸ ht.hasFPowerSeriesAt
  rw [coeff_series (h₁.comp hQ),coeff_series (h₂.comp hQ)]
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  exact sum_congr rfl fun c _ => by simp only [T,if_pos (c.length_le.trans hj)]

/-- The order-`k` coefficient along any analytic arc through zero is determined
by the order-`k` jet of the outer function. -/
theorem coeff_curve_jet [FiniteDimensional ℝ V] {f : V → ℝ} {p : ℝ → V}
    (hf : AnalyticAt ℝ f 0) (hp : AnalyticAt ℝ p 0)
    (hp0 : p 0 = 0) (k : ℕ) :
    Wave.coeff (f ∘ p) k = Wave.coeff (Wave.jet k f ∘ p) k :=
  coeff_curve_jet_of_le hf hp hp0 le_rfl

end Polygon.ShapeRate
