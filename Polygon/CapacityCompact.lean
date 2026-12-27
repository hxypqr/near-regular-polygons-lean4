import Polygon.CapacityPair

/-! Vanishing operator norm and normalized mass from compact embedding,
support of weak limits and exhaustion by interior tests. -/
noncomputable section
namespace Polygon.Capacity
open Filter
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : ℕ → ℕ → ℝ}

/-- The Rellich and support input. The test subspace represents smooth
compactly supported functions in the interior of the reference domain. -/
structure CompactInput (P : ∀ i, Pair H V (x i) (y i)) where
  inclusion : V →L[ℝ] H
  fixed : ∀ i, (P i).embed = inclusion
  tests : Submodule ℝ V
  exhausted : ∀ v ∈ tests, ∀ᶠ i in atTop, v ∈ (P i).K
  rellich : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ w : ℕ → V,
    (∀ i, w i ∈ (P (φ i)).Q) → (∃ C : ℝ, ∀ i, ‖w i‖ ≤ C) →
    ∃ (ψ : ℕ → ℕ) (v : V), StrictMono ψ ∧ v ∈ tests.topologicalClosure ∧
      (∀ t : V, Tendsto (fun i => ⟪w (ψ i), t⟫) atTop (𝓝 ⟪v,t⟫)) ∧
      Tendsto (fun i => inclusion (w (ψ i))) atTop (𝓝 (inclusion v))

namespace CompactInput
variable {P : ∀ i, Pair H V (x i) (y i)} (C : CompactInput P)

theorem harmonic_zero (w : ℕ → V) (hm : ∀ i, w i ∈ (P i).Q)
    (ho : ∀ i, ∀ t ∈ (P i).K, ⟪w i,t⟫ = 0) (hb : ∃ c : ℝ, ∀ i, ‖w i‖ ≤ c) :
    Tendsto (fun i => C.inclusion (w i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra he
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  obtain ⟨c,hc⟩ := hb
  obtain ⟨ψ,v,hψ,hv,hw,hs⟩ := C.rellich φ hφ (w ∘ φ) (fun i => hm _)
    ⟨c,fun i => hc _⟩
  have ht (t : V) (ht : t ∈ C.tests) : ⟪v,t⟫ = 0 := by
    have hg := (hφ.comp hψ).tendsto_atTop.eventually (C.exhausted t ht)
    apply tendsto_nhds_unique (hw t)
    apply tendsto_const_nhds.congr'
    filter_upwards [hg] with i hi
    exact (ho _ _ hi).symm
  have hz : v = 0 := by
    have hsub : (C.tests : Set V) ⊆ {t : V | ⟪v,t⟫ = 0} := fun t ht' => ht t ht'
    have hclosed : IsClosed {t : V | ⟪v,t⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hzero : ⟪v,v⟫ = 0 := closure_minimal hsub hclosed hv
    exact inner_self_eq_zero.mp hzero
  rw [hz,map_zero] at hs
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hs ε hε).exists
  exact hh (ψ i) hi

lemma error_bound (i : ℕ) (f : H) (hf : ‖f‖ ≤ 1) :
    ‖(P i).q f - (P i).k f‖ ≤ ‖C.inclusion‖ := by
  let w := (P i).q f - (P i).k f
  have h : ‖w‖^2 ≤ ‖C.inclusion‖ * ‖w‖ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(P i).q f - (P i).k f,(P i).q f - (P i).k f⟫ ≤ _
    rw [← (P i).form]
    have he : (P i).D f = C.inclusion w := by
      rw [← C.fixed i]
      exact (map_sub (P i).embed ((P i).q f) ((P i).k f)).symm
    rw [he]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hf).trans (C.inclusion.le_opNorm _)))
  change ‖w‖ ≤ _
  nlinarith [norm_nonneg C.inclusion]

include C in
theorem op_zero : Tendsto (fun i => ‖(P i).D‖) atTop (𝓝 0) := by
  have approx (i : ℕ) : ∃ f : H, ‖f‖ ≤ 1 ∧ ‖(P i).D‖ ≤ 2 * ‖(P i).D f‖ := by
    by_cases h : ‖(P i).D‖ = 0
    · exact ⟨0,by simp, by simp [h]⟩
    obtain ⟨f,hf,hh⟩ := (P i).D.exists_lt_apply_of_lt_opNorm
      (half_lt_self (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)))
    exact ⟨f,hf.le,by linarith⟩
  choose f hf hh using approx
  let w (i : ℕ) := (P i).q (f i) - (P i).k (f i)
  have h := C.harmonic_zero w
    (fun i => (P i).Q.sub_mem ((P i).q_mem _) ((P i).nested ((P i).k_mem _)))
    (fun i _ ht => (P i).orthogonal _ ht)
    ⟨_,fun i => C.error_bound i _ (hf i)⟩
  have he (i : ℕ) : C.inclusion (w i) = (P i).D (f i) := by
    rw [← C.fixed i]
    exact map_sub _ _ _
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp h).const_mul 2
  simp only [he,mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) hh ht

theorem missing_small (j : ℕ) :
    Tendsto (fun i => ‖C.inclusion ((P i).missing j)‖ / ‖(P i).missing j‖)
      atTop (𝓝 0) := by
  let w (i : ℕ) := ‖(P i).missing j‖⁻¹ • (P i).missing j
  have h := C.harmonic_zero w
    (fun i => (P i).Q.smul_mem _ ((P i).Q.smul_mem _
      ((P i).Q.sub_mem ((P i).q_mem _) ((P i).nested ((P i).k_mem _)))))
    (by
      intro i t ht
      rw [show w i = _ from rfl, real_inner_smul_left, (P i).missing_orthogonal j ht, mul_zero])
    (by
      refine ⟨1,fun i => ?_⟩
      unfold w
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      by_cases hz : ‖(P i).missing j‖ = 0
      · simp [hz]
      · exact (inv_mul_cancel₀ hz).le)
  apply (tendsto_zero_iff_norm_tendsto_zero.mp h).congr'
  filter_upwards with i
  unfold w
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

end CompactInput
end Polygon.Capacity

