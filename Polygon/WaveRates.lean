import Polygon.WaveInterpolation

/-! The interpolation argument with the semiclassical rates.  The exponent
of the derivative loss is fixed independently of differentiation order. -/
noncomputable section
namespace Polygon.Wave
open Real Filter Finset
open scoped Topology

def coeff (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  iteratedDerivWithin j f (Set.Icc 0 1) 0 / j.factorial

lemma expansion_coeff (f : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    expansion (coeff f) m s = taylorWithinEval f m (Set.Icc 0 1) 0 s := by
  rw [expansion, taylor_within_apply]
  apply sum_congr rfl
  intro j _
  rw [coeff, sub_zero, smul_eq_mul]
  ring

lemma power_zero {p : ℝ} (hp : 0 < p) : Tendsto (fun x : ℝ => x^p) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_rpow_const hp.le).tendsto 0
  rw [zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma choose_order (d : ℕ) (p : ℝ) :
    ∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ d ≤ m ∧ ε*d < 1/4 ∧ ε*d < -p+ε*(m+1) := by
  let ε : ℝ := 1/(8*(d+1:ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ hε] at hk
  refine ⟨ε,d+k,hε,by omega,?_,?_⟩
  · unfold ε
    field_simp
    linarith
  · push_cast
    linarith

private lemma normalized_bound {a ε C : ℝ} {d : ℕ} {g : ℝ → ℝ}
    (h : ε*d < a) (hg : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖g x‖ ≤ C*x^a) :
    Tendsto (fun x => g x/(x^ε)^d) (𝓝[>] 0) (𝓝 0) := by
  have ht := (power_zero (sub_pos.mpr h)).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin, hg] with x hx h₀
  change 0 < x at hx
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (x^ε)^d), Real.rpow_sub hx,
    Real.rpow_mul_natCast hx.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h₀ (by positivity)

/-- Uniform error of order one quarter in the small parameter. -/
def Small (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f h s‖ ≤ C*h^((1:ℝ)/4)

/-- A derivative loss of order `p`. For the trace difference the paper uses
`p = 5+r/2`. The constants can depend on the derivative order and the line. -/
def Loss (p : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ContDiffOn ℝ ((m:WithTop ℕ∞)+1) (f h) (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖iteratedDerivWithin (m+1) (f h) (Set.Icc 0 1) s‖ ≤ C*h^(-p)

private lemma grid_mem {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), x^ε*(i:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have ht := (power_zero hε).mul_const (i:ℝ)
  rw [zero_mul] at ht
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)] with x hx h
  have hx' : 0 < x := hx
  exact ⟨by positivity, le_of_lt h⟩

/-- Uniform error and fixed derivative loss imply convergence of each
Taylor coefficient of the difference to zero. -/
theorem taylor_decay {p : ℝ} {f : ℝ → ℝ → ℝ} (h₀ : Small f) (h₁ : Loss p f) (d : ℕ) :
    Tendsto (fun h => coeff (f h) d) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,m,hε,hd,hq,hm⟩ := choose_order d p
  obtain ⟨A,hA⟩ := h₀
  obtain ⟨C,hC⟩ := h₁ m
  refine recover (a := fun x => coeff (f x)) (power_zero hε) ?_ hd ?_ d le_rfl
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Real.rpow_pos_of_pos (show 0 < x from hx) ε).ne'
  intro i
  let s (x : ℝ) := x^ε*i.val
  have hsmall : Tendsto (fun x => f x (s x)/(x^ε)^d) (𝓝[>] 0) (𝓝 0) := by
    apply normalized_bound (C := A) hq
    filter_upwards [hA, grid_mem hε i.val] with x hA' hs
    exact hA' _ hs
  have hrem : Tendsto (fun x => (f x (s x) - expansion (coeff (f x)) m (s x)) / (x^ε)^d)
      (𝓝[>] 0) (𝓝 0) := by
    apply normalized_bound (C := C*(i.val:ℝ)^(m+1)/m.factorial) hm
    filter_upwards [self_mem_nhdsWithin, hC, grid_mem hε i.val] with x hx hC' hs
    change 0 < x at hx
    rw [expansion_coeff]
    refine (taylor_mean_remainder_bound zero_le_one hC'.1 hs hC'.2).trans ?_
    rw [sub_zero, Real.rpow_add hx, ← Nat.cast_succ, Real.rpow_mul_natCast hx.le]
    rw [mul_pow, Nat.succ_eq_add_one]
    exact le_of_eq (by ring)
  have hl := hsmall.sub hrem
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards with x
  unfold s
  ring

end Polygon.Wave

