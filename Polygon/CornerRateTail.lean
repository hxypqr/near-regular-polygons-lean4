import Polygon.ShapeRate
import Polygon.Basic

/-! A quadratic pathwise weight preserves the exponential rate of
an unweighted disk-exit estimate. We split into shells at times
t/(n+1). This avoids additional moment assumptions on the bridge. -/

noncomputable section
namespace Polygon.CornerRate
open MeasureTheory Filter Topology Real Set ShapeRate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma sum_geom (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1/4) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n:ℝ)+2) * q^(n+1)) ≤ 4*q := by
  have h (n : ℕ) : (n:ℝ)+2 ≤ 2 * (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h' (n : ℕ) : ((n:ℝ)+2) * q^(n+1) ≤
      4*q*(1/2:ℝ)^n - 4*q*(1/2:ℝ)^(n+1) := by
    calc
      _ ≤ (2 * (2:ℝ)^n)*q^(n+1) :=
        mul_le_mul_of_nonneg_right (h n) (by positivity)
      _ = 2*q*(2*q)^n := by rw [mul_pow,pow_succ]; ring
      _ ≤ 2*q*(1/2:ℝ)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  refine (Finset.sum_le_sum (fun n _ => h' n)).trans ?_
  rw [Finset.sum_range_sub' (f:=fun n => 4*q*(1/2:ℝ)^n)]
  simp only [pow_zero,mul_one]
  exact sub_le_self _ (by positivity)

/-- If a path is charged by at most C(n+2) on its first successful
enclosing disk, and the failure probabilities are at most q^(n+1),
the expected charge is at most 4Cq. -/
theorem shell_bound (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet (S n))
    {q C : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/4) (hC : 0 ≤ C)
    (hprob : ∀ n, μ.real (S n) ≤ q^(n+1))
    {D : Ω → ℝ} (hD : Integrable D μ)
    (hw : ∀ᵐ ω ∂μ, D ω = 0 ∨ ∃ n, ω ∈ S n ∧ ‖D ω‖ ≤ C*((n:ℝ)+2)) :
    ‖∫ ω, D ω ∂μ‖ ≤ 4*C*q := by
  classical
  let g (n : ℕ) := (S n).indicator (fun _ => C*((n:ℝ)+2))
  let G (N : ℕ) (ω : Ω) := ∑ n ∈ Finset.range N, g n ω
  have hg (n : ℕ) : Integrable (g n) μ := (integrable_const _).indicator (hS n)
  have hg₀ (n : ℕ) (ω : Ω) : 0 ≤ g n ω := by
    by_cases h : ω ∈ S n
    · simp only [g,indicator_of_mem h]; positivity
    · simp [g,h]
  have hG (N : ℕ) : Integrable (G N) μ :=
    integrable_finsetSum _ (fun n _ => hg n)
  have hG₀ (N : ℕ) (ω : Ω) : 0 ≤ G N ω :=
    Finset.sum_nonneg fun _ _ => hg₀ _ _
  have hG' (N : ℕ) : (∫ ω, G N ω ∂μ) ≤ 4*C*q := by
    unfold G
    rw [integral_finsetSum _ (fun n _ => hg n)]
    calc
      _ ≤ ∑ n ∈ Finset.range N, C * (((n:ℝ)+2) * q^(n+1)) := by
        refine Finset.sum_le_sum ?_
        intro n _
        unfold g
        rw [integral_indicator_const _ (hS n),smul_eq_mul,← mul_assoc C,mul_comm]
        exact mul_le_mul_of_nonneg_left (hprob n) (by positivity)
      _ ≤ 4*C*q := by
        rw [← Finset.mul_sum,mul_comm 4 C,mul_assoc]
        exact mul_le_mul_of_nonneg_left (sum_geom _ hq hu _) hC
  let F (N : ℕ) (ω : Ω) := min ‖D ω‖ (G N ω)
  have hi (n : ℕ) : Integrable (F n) μ := hD.norm.inf (hG n)
  have ht : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 (∫ ω, ‖D ω‖ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => ‖D ω‖)
      (fun n => (hi n).aestronglyMeasurable) hD.norm
    · intro n
      filter_upwards with ω
      rw [Real.norm_of_nonneg (show 0 ≤ F n ω from le_min (norm_nonneg _) (hG₀ n ω))]
      exact min_le_left _ _
    · filter_upwards [hw] with ω hω
      refine tendsto_const_nhds.congr' ?_
      rcases hω with h | ⟨n,hn,he⟩
      · filter_upwards with N
        unfold F
        rw [h,norm_zero,min_eq_left (hG₀ N ω)]
      filter_upwards [eventually_gt_atTop n] with N hN
      have hle : g n ω ≤ G N ω :=
        Finset.single_le_sum (f:=fun i => g i ω) (fun _ _ => hg₀ _ _) (Finset.mem_range.mpr hN)
      unfold g at hle
      rw [indicator_of_mem hn] at hle
      exact (min_eq_left (he.trans hle)).symm
  exact (norm_integral_le_integral_norm _).trans <| le_of_tendsto ht
    (Eventually.of_forall fun n =>
      (integral_mono (hi n) (hG n) (fun _ => min_le_right _ _)).trans (hG' n))


/-- A diameter-a open allowance for a disk enclosing the scaled path. -/
def Fits (a t : ℝ) (H : Set Plane) : Prop :=
  ∃ (c : Plane) (r : ℝ), 0 ≤ r ∧ H ⊆ Metric.closedBall c r ∧ 2*sqrt (2*t)*r < a

def bad (H : Ω → Set Plane) (a t : ℝ) : Set Ω := {ω | ¬ Fits a t (H ω)}

/-- The unweighted upper estimate for one fixed diameter threshold. -/
def DiskUpper (μ : Measure Ω) (H : Ω → Set Plane) (a : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < a^2 → ∀ᶠ t in 𝓝[>] (0:ℝ),
    MeasurableSet (bad H a t) ∧ μ.real (bad H a t) ≤ damp b t

private lemma fits_small {H : Set Plane} (h : Bornology.IsBounded H)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ n : ℕ, Fits a (t / ((n:ℝ)+1)) H := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h
  let R := max r 0
  obtain ⟨n,hn⟩ := exists_nat_gt (8*t*R^2/a^2)
  refine ⟨n,0,R,le_max_right _ _,hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)),?_⟩
  rw [div_lt_iff₀ (by positivity)] at hn
  have hsq : (2*sqrt (2*(t/((n:ℝ)+1)))*R)^2 < a^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    field_simp
    nlinarith
  nlinarith

private lemma shell_charge {H : Set Plane} {a C t D : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hC : 0 ≤ C)
    (h : Bornology.IsBounded H) (hexact : Fits a t H → D = 0)
    (hbound : ∀ c r, 0 ≤ r → H ⊆ Metric.closedBall c r →
      ‖D‖ ≤ C*(1+(2*sqrt (2*t)*r)^2)) :
    D = 0 ∨ ∃ n : ℕ, ¬Fits a (t/((n:ℝ)+1)) H ∧ ‖D‖ ≤ C*(1+a^2)*((n:ℝ)+2) := by
  classical
  let p (n : ℕ) := Fits a (t/((n:ℝ)+1)) H
  have he : ∃ n, p n := fits_small h ha ht
  have hf := Nat.find_spec he
  cases hn : Nat.find he with
  | zero =>
    rw [hn] at hf
    exact Or.inl (hexact (by simpa [p] using hf))
  | succ n =>
    refine Or.inr ⟨n,Nat.find_min he (by omega : n < Nat.find he),?_⟩
    rw [hn] at hf
    obtain ⟨c,r,hr,hs,hfit⟩ := hf
    apply (hbound c r hr hs).trans
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC
    have hsq := pow_le_pow_left₀ (by positivity) hfit.le 2
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)] at hsq
    field_simp at hsq
    push_cast at hsq
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

variable {H : Ω → Set Plane} {a b : ℝ}

theorem DiskUpper.weighted (hp : DiskUpper μ H a)
    (hH : ∀ᵐ ω ∂μ, Bornology.IsBounded (H ω)) (ha : 0 < a)
    (hb : 0 < b) (hab : b < a^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (D : Ω → ℝ) (C : ℝ), 0 ≤ C →
      Integrable D μ →
      (∀ᵐ ω ∂μ, (Fits a t (H ω) → D ω = 0) ∧
        ∀ c r, 0 ≤ r → H ω ⊆ Metric.closedBall c r →
          ‖D ω‖ ≤ C*(1+(2*sqrt (2*t)*r)^2)) →
      ‖∫ ω, D ω ∂μ‖ ≤ 4*(C*(1+a^2))*damp b t := by
  obtain ⟨T,hT,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hp b hb hab)
  filter_upwards [Ioo_mem_nhdsGT hT,
    (damp_zero hb).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with t ht hq
  intro D C hC hi hw
  have ht' : 0 < t := ht.1
  have h (n : ℕ) : MeasurableSet (bad H a (t/((n:ℝ)+1))) ∧
      μ.real (bad H a (t/((n:ℝ)+1))) ≤ (damp b t)^(n+1) := by
    have hs : t/((n:ℝ)+1) ∈ Ioo 0 T :=
      ⟨by positivity,lt_of_le_of_lt (div_le_self ht'.le (by simp)) ht.2⟩
    have heq : (damp b t)^(n+1) = damp b (t/((n:ℝ)+1)) := by
      rw [damp_pow]
      unfold damp
      congr 1
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    rw [heq]
    exact hsmall hs
  refine shell_bound (fun n => bad H a (t/((n:ℝ)+1))) (fun n => (h n).1)
    (damp_pos _ _).le hq.le (by positivity) (fun n => (h n).2) hi ?_
  filter_upwards [hH,hw] with ω ho hω
  exact shell_charge ha ht' hC ho hω.1 hω.2

end Polygon.CornerRate
