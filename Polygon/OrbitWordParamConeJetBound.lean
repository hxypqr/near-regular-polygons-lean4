import Polygon.OrbitWordParamConeJetAverage

/-! # Uniform spatial seminorm estimates, independent of oscillation of the weight -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab.Jet
open Real Filter Topology MeasureTheory Set 
open scoped ContDiff
variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [CompleteSpace F] {U : Set X} {G : X → ℝ → F} {a b : ℝ} {f : ℝ → ℂ}

omit [CompleteSpace F] in
theorem avg_bound (hU : IsCompact U)
    (hG : ∀ z ∈ U ×ˢ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry G) z) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ U, ∀ f : ℝ → ℂ, IntegrableOn f (Ioc a b) →
      ‖iteratedFDeriv ℝ j (avg a b G f) x‖ ≤ M * ∫ t in Ioc a b, ‖f t‖ := by
  induction j generalizing F with
  | zero =>
    have hc : ContinuousOn (Function.uncurry G) (U ×ˢ Icc a b) :=
      fun z hz => (hG z hz).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := (hU.prod isCompact_Icc).exists_bound_of_continuousOn hc
    refine ⟨max 0 M,by positivity,fun x hx f hf => ?_⟩
    rw [norm_iteratedFDeriv_zero,←integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hM (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩).trans (le_max_right ..)) (norm_nonneg _)

  | succ j ih =>
    have h₁ (z) (hz : z ∈ U ×ˢ Icc a b) :
        ContDiffAt ℝ ∞ (Function.uncurry (first G)) z :=
      first_smooth (n:=∞) (by simpa using hG z hz)
    obtain ⟨M,hM,hm⟩ := ih h₁
    refine ⟨M,hM,fun x hx f hf => ?_⟩
    obtain ⟨V,hV,ho,he⟩ := strip (x:=x) (G:=G) (a:=a) (b:=b)
      (fun t ht => hG _ ⟨hx,ht⟩) 1
    simp only [Nat.cast_one] at he
    have hD : fderiv ℝ (avg a b G f) =ᶠ[𝓝 x] avg a b (first G) f := by
      filter_upwards [hV] with y hy using (first_avg ho he hf hy).fderiv
    rw [←norm_iteratedFDeriv_fderiv,(hD.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    exact hm x hx f hf

end Polygon.Transfer.NormalForm.Cone.Slab.Jet
