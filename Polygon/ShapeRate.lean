import Polygon.WaveRates
import Polygon.Four
import Polygon.HeatSpan

/-! Section 3. Uniform exponential errors on a real interval are inherited
by every fixed Taylor coefficient, with an arbitrarily small loss in rate.
We apply the same finite grid inversion as in the wave argument. -/
noncomputable section
namespace Polygon.ShapeRate
open Filter Real Topology Wave Finset

def damp (b t : ℝ) : ℝ := exp (-b/t)

lemma damp_pos (b t : ℝ) : 0 < damp b t := exp_pos _

lemma div_damp (a b t : ℝ) : damp a t / damp b t = damp (a-b) t := by
  unfold damp
  rw [← exp_sub]
  congr 1
  ring

lemma damp_pow (a t : ℝ) (j : ℕ) : (damp a t)^j = damp (a*j) t := by
  unfold damp
  rw [← exp_nat_mul]
  congr 1
  ring

lemma damp_limit {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Tendsto (fun t => damp b t * (t⁻¹)^j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (HeatSpan.exp_power b hb j).comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def,damp,div_eq_mul_inv,neg_mul] using ht

lemma damp_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (damp b) (𝓝[>] 0) (𝓝 0) := by simpa using damp_limit hb 0

lemma choose_mesh {c b : ℝ} (h : c < b) (k : ℕ) :
    ∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ k ≤ m ∧ c+ε*k < b ∧ c+ε*k < ε*(m+1) := by
  let ε := (b-c)/((k:ℝ)+1)
  have hε : 0 < ε := by unfold ε; exact div_pos (by linarith) (by positivity)
  obtain ⟨i,hi⟩ := exists_nat_gt (c/ε)
  rw [div_lt_iff₀ hε] at hi
  refine ⟨ε,k+i,hε,by omega,?_,?_⟩
  · have he : ε*((k:ℝ)+1) = b-c := div_mul_cancel₀ _ (by positivity)
    linarith
  · push_cast
    nlinarith

/-- After subtracting the area, perimeter and corner terms, a fixed arc has
a small residual and at most polynomial derivative growth in inverse time. -/
structure Arc (f : ℝ → ℝ → ℝ) (b : ℝ) : Prop where
  error : ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f t s‖ ≤ A*damp b t
  derivatives : ∀ m : ℕ, ∃ (p : ℕ) (B : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ContDiffOn ℝ ((m:WithTop ℕ∞)+1) (f t) (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖iteratedDerivWithin (m+1) (f t) (Set.Icc 0 1) s‖ ≤ B*(t⁻¹)^p

lemma compare {c b ε A : ℝ} {k p : ℕ} {g : ℝ → ℝ}
    (h : c+ε*k < b)
    (hbound : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖g t‖ ≤ A*(t⁻¹)^p*damp b t) :
    Tendsto (fun t => g t / damp c t / (damp ε t)^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (damp_limit (sub_pos.mpr h) p).const_mul A
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hbound] with t he
  rw [norm_div, norm_div,Real.norm_of_nonneg (damp_pos _ _).le,
    Real.norm_of_nonneg (pow_nonneg (damp_pos _ _).le k),damp_pow]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he (damp_pos _ _).le)
    (damp_pos _ _).le).trans_eq ?_
  rw [mul_div_assoc,div_damp,mul_div_assoc,div_damp,show b-c-ε*k = b-(c+ε*k) by ring]
  ring

theorem Arc.rate {f : ℝ → ℝ → ℝ} {c b : ℝ} (hf : Arc f b) (h : c < b) (k : ℕ) :
    Tendsto (fun t => coeff (f t) k / damp c t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨ε,m,hε,hk,h₁,h₂⟩ := choose_mesh h k
  obtain ⟨A,hA⟩ := hf.error
  obtain ⟨p,B,hB⟩ := hf.derivatives m
  refine recover (a := fun t j => coeff (f t) j / damp c t) (damp_zero hε)
    (Eventually.of_forall fun t => (damp_pos ε t).ne') hk ?_ k le_rfl
  intro i
  let s (t : ℝ) := damp ε t * i.val
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), s t ∈ Set.Icc (0:ℝ) 1 := by
    have ht := (damp_zero hε).mul_const (i.val:ℝ)
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with t ht
    exact ⟨mul_nonneg (damp_pos _ _).le (by positivity),ht.le⟩
  have hsmall : Tendsto (fun t => f t (s t) / damp c t / (damp ε t)^k)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply compare (p := 0) (A := A) h₁
    filter_upwards [hA,hs] with t he hs'
    simpa only [pow_zero,mul_one] using he (s t) hs'
  have hrem : Tendsto (fun t =>
      (f t (s t) - expansion (coeff (f t)) m (s t)) / damp c t / (damp ε t)^k)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply compare (p := p) (A := B*i.val^(m+1)/m.factorial) h₂
    filter_upwards [hB,hs] with t hb hs'
    rw [expansion_coeff]
    refine (taylor_mean_remainder_bound zero_le_one hb.1 hs' hb.2).trans_eq ?_
    unfold s
    rw [sub_zero,mul_pow,damp_pow,Nat.cast_succ]
    ring
  have hl := hsmall.sub hrem
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards with t
  have he : expansion (fun j => coeff (f t) j / damp c t) m (s t) =
      expansion (coeff (f t)) m (s t) / damp c t := by
    rw [expansion,expansion,Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring
  change _ = expansion (fun j => coeff (f t) j / damp c t) m (s t) / (damp ε t)^k
  rw [he]
  ring

/-- Residuals of scalar invariant jet rows are finite linear combinations
of coefficients on test arcs. Weights are independent of heat time. -/
def Realization (q : ℝ → ℝ) : Prop :=
  ∃ (A B C b : ℝ) (m : ℕ) (a : Fin m → ℝ) (k : Fin m → ℕ)
    (f : Fin m → ℝ → ℝ → ℝ), 0.30 < b ∧ (∀ i, Arc (f i) b) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), q t - (A+B*sqrt t+C*t) =
      ∑ i, a i * coeff (f i t) (k i)

theorem expansion_of_arcs {q : ℝ → ℝ} (h : Realization q) : Four.Expansion q := by
  obtain ⟨A,B,C,b,m,a,k,f,hb,hf,hq⟩ := h
  have hl : Tendsto (fun t => ∑ i, a i * (coeff (f i t) (k i) / damp 0.30 t))
      (𝓝[>] (0:ℝ)) (𝓝 (∑ _i : Fin m, (0:ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [mul_zero] using ((hf i).rate hb (k i)).const_mul (a i)
  rw [sum_const_zero] at hl
  refine ⟨A,B,C,1,zero_le_one,?_⟩
  filter_upwards [hq,hl.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with t h ht
  rw [h,one_mul]
  simp only [← mul_div_assoc,← Finset.sum_div,abs_div,abs_of_pos (damp_pos _ _)] at ht
  exact ((div_lt_iff₀ (damp_pos _ _)).mp ht).le.trans_eq (one_mul _)

end Polygon.ShapeRate
