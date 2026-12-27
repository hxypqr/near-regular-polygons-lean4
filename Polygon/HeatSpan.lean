import Polygon.Basic

/-! Separation of the cluster jets from heat observations. We use all
positive times, as needed by the exact spectrum argument. The normalization
and the sign/factorial constants are absorbed into the coefficients. -/
noncomputable section
open Real Filter Topology Finset
namespace Polygon.HeatSpan

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def poly (v : ℕ → U) (k : ℕ) (t : ℝ) : U :=
  ∑ j ∈ range k, t^j • v j

lemma top_coeff (v : ℕ → U) (k : ℕ) :
    Tendsto (fun t : ℝ => (t^k)⁻¹ • poly v (k+1) t) atTop (𝓝 (v k)) := by
  have hs : Tendsto (fun t : ℝ => ∑ j ∈ range k, (t^j/t^k) • v j) atTop
      (𝓝 (∑ _j ∈ range k, (0:U))) := by
    refine tendsto_finsetSum _ ?_
    intro j hj
    simpa only [zero_smul] using
      (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (mem_range.mp hj)).smul_const (v j)
  simp only [sum_const_zero] at hs
  have ht := hs.add_const (v k)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [poly,sum_range_succ,smul_add,inv_smul_smul₀ (pow_ne_zero k ht.ne'),
    smul_sum,smul_smul,div_eq_inv_mul]

lemma scaled_null {g : ℝ → U} (hg : Tendsto g atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun t => (t^k)⁻¹ • g t) atTop (𝓝 0) := by
  by_cases h : k = 0
  · simpa [h]
  simpa only [Function.comp_apply,smul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) h)).smul hg

/-- A vector polynomial that is asymptotic to a curve in a closed subspace
has all coefficients in that subspace. -/
lemma poly_mem (S : Submodule ℝ U) (hc : IsClosed (S : Set U)) (v : ℕ → U)
    (k : ℕ) (f : ℝ → U) (hf : ∀ᶠ t in atTop, f t ∈ S)
    (he : Tendsto (fun t => f t - poly v k t) atTop (𝓝 0)) :
    ∀ j < k, v j ∈ S := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hv : v k ∈ S := by
      have h := (scaled_null he k).add (top_coeff v k)
      rw [zero_add] at h
      apply hc.mem_of_tendsto h
      filter_upwards [hf] with t ht
      rw [← smul_add,sub_add_cancel]
      exact S.smul_mem _ ht
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · refine ih (fun t => f t - t^k • v k) (hf.mono fun t ht =>
        S.sub_mem ht (S.smul_mem _ hv)) ?_ j hj
      apply he.congr'
      filter_upwards with t
      rw [poly,sum_range_succ,poly]
      abel
    · exact hv

def term (level : ℕ → ℝ) (v : ℕ → ℕ → U) (k i : ℕ) (t : ℝ) : U :=
  exp (-(level i * t)) • poly (v i) (k+1) t

def partialHeat (level : ℕ → ℝ) (v : ℕ → ℕ → U) (k m : ℕ) (t : ℝ) : U :=
  ∑ i ∈ range m, term level v k i t

/-- Finite-cluster expansions with exponentially smaller remainder.
The large-time inequality is needed only along cofinal reference gaps. -/
structure Expansion (a : ℝ → U) (k : ℕ) where
  level : ℕ → ℝ
  strict : StrictMono level
  v : ℕ → ℕ → U
  scale : ℝ → ℝ
  tail : ∀ i : ℕ, ∃ m : ℕ, i < m ∧ ∃ H C : ℝ, level i < H ∧
    ∀ᶠ t in atTop, ‖scale t • a t - partialHeat level v k m t‖ ≤ C * exp (-(H*t))

lemma exp_power (b : ℝ) (hb : 0 < b) (j : ℕ) :
    Tendsto (fun t : ℝ => exp (-(b*t)) * t^j) atTop (𝓝 0) := by
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop hb)
  have h₂ := h₁.div_const (b^j)
  rw [zero_div] at h₂
  apply h₂.congr'
  filter_upwards with t
  simp only [Function.comp_apply,id_eq,mul_pow]
  field_simp

variable {a : ℝ → U} {k : ℕ} (D : Expansion a k)

lemma Expansion.faster {i j : ℕ} (h : i < j) :
    Tendsto (fun t => exp (D.level i*t) • term D.level D.v k j t) atTop (𝓝 0) := by
  have hs : Tendsto (fun t => ∑ r ∈ range (k+1),
      (exp (-((D.level j - D.level i)*t)) * t^r) • D.v j r)
      atTop (𝓝 (∑ _r ∈ range (k+1), (0:U))) := by
    apply tendsto_finsetSum
    intro r _
    simpa only [zero_smul] using
      (exp_power _ (sub_pos.mpr (D.strict h)) r).smul_const (D.v j r)
  simp only [sum_const_zero] at hs
  apply hs.congr'
  filter_upwards with t
  simp only [term,poly,smul_smul,smul_sum,← mul_assoc,← Real.exp_add,
    show D.level i*t + -(D.level j*t) = -((D.level j-D.level i)*t) by ring]

lemma Expansion.residual (i : ℕ) :
    Tendsto (fun t => exp (D.level i*t) •
      (D.scale t • a t - partialHeat D.level D.v k (i+1) t)) atTop (𝓝 0) := by
  obtain ⟨m, hm, H, C, hH, ht⟩ := D.tail i
  have hrem : Tendsto (fun t => exp (D.level i*t) •
      (D.scale t • a t - partialHeat D.level D.v k m t)) atTop (𝓝 0) := by
    have h := (exp_power _ (sub_pos.mpr hH) 0).const_mul C
    simp only [pow_zero,mul_one,mul_zero] at h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [ht] with t hbound
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left hbound (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have hfin : Tendsto (fun t => ∑ j ∈ Ico (i+1) m, exp (D.level i*t) • term D.level D.v k j t)
      atTop (𝓝 (∑ _j ∈ Ico (i+1) m, (0:U))) :=
    tendsto_finsetSum _ (fun _ hj => D.faster (mem_Ico.mp hj).1)
  simp only [sum_const_zero] at hfin
  have h := hrem.add hfin
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with t
  rw [← smul_sum,← smul_add,partialHeat,← sum_range_add_sum_Ico _ hm,partialHeat]
  congr 1
  abel

variable [FiniteDimensional ℝ U]

theorem Expansion.coefficients (i : ℕ) :
    ∀ j ≤ k, D.v i j ∈ Submodule.span ℝ (a '' Set.Ioi 0) := by
  let S := Submodule.span ℝ (a '' Set.Ioi 0)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hs (t : ℝ) : partialHeat D.level D.v k i t ∈ S := by
      apply S.sum_mem
      intro m hm
      apply S.smul_mem
      exact S.sum_mem fun j hj =>
        S.smul_mem _ (ih m (mem_range.mp hm) j (Nat.le_of_lt_succ (mem_range.mp hj)))
    let f (t : ℝ) := exp (D.level i*t) • (D.scale t • a t - partialHeat D.level D.v k i t)
    have hf : ∀ᶠ t in atTop, f t ∈ S := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact S.smul_mem _ (S.sub_mem (S.smul_mem _ (Submodule.subset_span ⟨t,ht,rfl⟩)) (hs t))
    have he : Tendsto (fun t => f t - poly (D.v i) (k+1) t) atTop (𝓝 0) := by
      apply (D.residual i).congr'
      filter_upwards with t
      unfold f partialHeat
      rw [sum_range_succ,← sub_sub,smul_sub,term,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]
    exact fun j hj => poly_mem S S.closed_of_finiteDimensional _ _ _ hf he j (Nat.lt_succ_of_le hj)

end Polygon.HeatSpan
