import Polygon.HeatLocateShort

/-! # Extrapolating the heat trace from a short interval

At a target time b use mesh h = b/(18m). Expand each exponential in
powers of exp(-hλ)-1 around time 16mh. The first m differences use only
times through 17mh. The sum of the remaining terms is bounded by
2^(-m) times the heat trace at 8mh, uniformly in the body. -/

noncomputable section
namespace Polygon.HeatSample
open Filter Topology Real Finset

private def forward (K : Body) (h : ℝ) : ℕ → ℝ → ℝ
  | 0, a => heat K a
  | k+1, a => forward K h k (a+h) - forward K h k a

private theorem forward_sum (K : Body) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (k : ℕ) :
    HasSum (fun j => exp (-a * eigen K j) * (exp (-h * eigen K j) - 1)^k)
      (forward K h k a) := by
  induction k generalizing a with
  | zero => simpa only [forward, heat, pow_zero, mul_one] using (heat_summable K ha).hasSum
  | succ k ih =>
    rw [forward]
    refine ((ih (add_pos ha hh)).sub (ih ha)).congr_fun fun j => ?_
    rw [neg_add,add_mul,exp_add,pow_succ]
    ring

private theorem advance (K : Body) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (n : ℕ) :
    heat K (a+n*h) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * forward K h k a := by
  unfold heat
  apply HasSum.tsum_eq
  refine (hasSum_sum (s:=range (n+1)) fun k _ =>
    (forward_sum K ha hh k).mul_left (n.choose k : ℝ)).congr_fun fun j => ?_
  have he : exp (-h * eigen K j)^n =
      ∑ k ∈ range (n+1), (exp (-h * eigen K j) - 1)^k * (n.choose k : ℝ) := by
    simpa only [sub_add_cancel, one_pow, mul_one] using
      add_pow (exp (-h * eigen K j) - 1) 1 n
  rw [show -(a+n*h)*eigen K j = -a*eigen K j + n*(-h*eigen K j) by ring,
    exp_add,exp_nat_mul,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem power_gain {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x^8 * (1-x) ≤ 1/8 := by
  have he : 8*x^8 ≤ ∑ j ∈ range 8, x^j := by
    calc
      _ = ∑ _j ∈ range 8, x^8 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one hx hx' (mem_range.mp hj).le
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hx'),
    geom_sum_mul x 8, pow_nonneg hx 8]

private theorem forward_bound (K : Body) {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    {m k : ℕ} (he : a = 16*m*h) (hm : m ≤ k) :
    |forward K h k a| ≤ (1/8:ℝ)^m * heat K (a/2) := by
  rw [← Real.norm_eq_abs]
  refine (forward_sum K ha hh k).norm_le_of_bounded
    (((heat_summable K (half_pos ha)).hasSum).mul_left _) fun j => ?_
  let x := exp (-h * eigen K j)
  have hx : 0 ≤ x := (exp_pos _).le
  have hx' : x ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) (eigen_nonneg K j))
  have e : exp (-a*eigen K j) = (x^8)^m * exp (-(a/2)*eigen K j) := by
    unfold x
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,he]
    norm_num
    ring_nf
  change ‖exp (-a * eigen K j) * (x-1)^k‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,norm_pow,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx'),neg_sub,e,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  calc
    _ ≤ (x^8)^m * (1-x)^m := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr hx') (sub_le_self 1 hx) hm) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (power_gain hx hx') _

private def extrapolate (K : Body) (a h : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (2*m+1), ((2*m).choose k : ℝ) * (if k ≤ m then forward K h k a else 0)

private theorem approx_error (K : Body) {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    {m : ℕ} (he : a = 16*m*h) :
    |heat K (a+↑(2*m)*h) - extrapolate K a h m| ≤ (1/2:ℝ)^m * heat K (a/2) := by
  rw [advance K ha hh, extrapolate, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range (2*m+1), ((2*m).choose k : ℝ) * ((1/8:ℝ)^m * heat K (a/2)) := by
      apply sum_le_sum
      intro k _
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      split_ifs with hk
      · rw [sub_self,abs_zero]
        exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (exp_pos _).le)
      · rw [sub_zero]
        exact forward_bound K ha hh he (by omega)
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,
        pow_mul,← mul_assoc,← mul_pow]
      norm_num

private theorem forward_limit {K : ℕ → Body} {R : Body}
    (a h : ℚ) (k : ℕ)
    (hl : ∀ j : ℕ, j ≤ k → Tendsto (fun i => heat (K i) (↑(a+j*h)))
      atTop (𝓝 (heat R (↑(a+j*h))))) :
    Tendsto (fun i => forward (K i) h k a) atTop (𝓝 (forward R h k a)) := by
  induction k generalizing a with
  | zero => simpa only [forward,Nat.cast_zero,zero_mul,add_zero] using hl 0 le_rfl
  | succ k ih =>
    simp only [forward, ← Rat.cast_add]
    apply Tendsto.sub (ih (a+h) ?_) (ih a fun j hj => hl j (by omega))
    intro j hj
    have hh := hl (j+1) (by omega)
    rw [show (a+h+j*h) = a+↑(j+1)*h by push_cast; ring]
    exact hh

private theorem longer_limit {K : ℕ → Body} {R : Body}
    {b : ℚ} (hb : 0 < b)
    (hl : ∀ t : ℚ, 0 < t → t ≤ 17/18*b → Tendsto (fun i => heat (K i) (t:ℝ))
      atTop (𝓝 (heat R (t:ℝ)))) :
    Tendsto (fun i => heat (K i) (b:ℝ)) atTop (𝓝 (heat R (b:ℝ))) := by
  let a : ℚ := 8/9*b
  have ha : 0 < a := by unfold a; positivity
  have hc : Tendsto (fun i => heat (K i) ((a:ℝ)/2)) atTop (𝓝 (heat R ((a:ℝ)/2))) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using
      hl (a/2) (half_pos ha) (by unfold a; linarith)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (2*heat R ((a:ℝ)/2)+1)
  rw [zero_mul] at hs
  obtain ⟨m,hm,hme⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (hs.eventually (gt_mem_nhds (half_pos hε)))).exists
  let h : ℚ := b / (18*m)
  have hh : 0 < h := by unfold h; positivity
  have he : 18*(m:ℚ)*h = b := mul_div_cancel₀ _ (by positivity)
  have h1 : (a:ℝ) = 16*m*(h:ℝ) := by
    have h' : a = 16*m*h := by unfold a; linarith only [he]
    exact_mod_cast h'
  have h2 : (a:ℝ) + ↑(2*m)* (h:ℝ) = (b:ℝ) := by
    have h' : a + ↑(2*m)*h = b := by unfold a; push_cast; linarith only [he]
    exact_mod_cast h'
  have hf : Tendsto (fun i => extrapolate (K i) a h m)
      atTop (𝓝 (extrapolate R a h m)) := by
    apply tendsto_finsetSum
    intro k _
    apply Tendsto.const_mul
    by_cases hk : k ≤ m
    · simp only [if_pos hk]
      apply forward_limit
      intro j hj
      apply hl _ (by positivity)
      have hj' : (j:ℚ) ≤ m := by exact_mod_cast hj.trans hk
      unfold a
      linarith only [he,mul_le_mul_of_nonneg_right hj' hh.le]
    · simp only [if_neg hk]
      exact tendsto_const_nhds
  have he' (P : Body) :
      |heat P (b:ℝ) - extrapolate P a h m| ≤ (1/2:ℝ)^m * heat P ((a:ℝ)/2) := by
    rw [← h2]
    exact approx_error P (by exact_mod_cast ha) (by exact_mod_cast hh) h1
  filter_upwards [Metric.tendsto_nhds.mp hf _ (half_pos hε),
    hc.eventually (gt_mem_nhds (lt_add_one _))] with i hi hi'
  rw [Real.dist_eq] at hi ⊢
  have hu := mul_le_mul_of_nonneg_left hi'.le (show 0 ≤ (1/2:ℝ)^m by positivity)
  have hi₁ := abs_le.mp ((he' (K i)).trans hu)
  have hi₂ := abs_le.mp (he' R)
  have hi₃ := abs_lt.mp hi
  apply abs_lt.mpr
  constructor <;> linarith only [hi₁.1,hi₁.2,hi₂.1,hi₂.2,hi₃.1,hi₃.2,hme]

/-- Sequential continuation from the rational samples of a short interval. -/
theorem extend_times {K : ℕ → Body} {R : Body} {b : ℝ} (hb : 0 < b)
    (h : ∀ t : ℚ, 0 < t → (t : ℝ) < b →
      Tendsto (fun i => heat (K i) (t:ℝ)) atTop (𝓝 (heat R (t:ℝ))))
    (u : ℚ) (hu : 0 < u) :
    Tendsto (fun i => heat (K i) (u:ℝ)) atTop (𝓝 (heat R (u:ℝ))) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 17/18)
    (by norm_num)).mul_const (u:ℝ)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hb)).exists
  change (17/18:ℝ)^n * u < b at hn
  clear ht
  induction n generalizing u with
  | zero => exact h u hu (by simpa only [pow_zero,one_mul] using hn)
  | succ n ih =>
    refine longer_limit hu fun t ht htu => ih t ht ?_
    have h' : (t:ℝ) ≤ (17/18:ℝ)*u := by
      simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
        (Rat.cast_le.mpr htu : (t:ℝ) ≤ ↑(17/18*u))
    rw [pow_succ,mul_assoc] at hn
    exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_lt hn

/-- For arbitrary convex competitors finitely many distinct heat times suffice
for localization. All times may be chosen below any prescribed bound. -/
theorem short_locate {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∃ (ε : ℝ) (J : ℕ) (t : Fin J → ℝ), 0 < ε ∧ (∀ i, t i ∈ Set.Ioo 0 b) ∧
      Function.Injective t ∧ ∀ P K : Body, gap P R < ε →
      (∀ i, |heat P (t i) - heat K (t i)| ≤ ε) → gap K R < r := by
  refine short_locate_of_extend hn hR hr hb fun K h m => ?_
  simpa only [Rat.cast_add,Rat.cast_natCast,Rat.cast_one] using
    extend_times hb h (m+1) (by positivity)

end Polygon.HeatSample
