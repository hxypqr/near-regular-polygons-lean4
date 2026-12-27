import Polygon.OrbitHexWaveFourier

/-! Uniform rapid decay of the scaled Fourier coefficients, followed
by exact pointwise reconstruction of the untruncated multiplier. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology MeasureTheory
open scoped ContDiff

variable {a : ℝ → ℂ} {p : ℝ → ℝ}

lemma Amplitude.bounded (ha : Amplitude a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p h k, ‖fc (signal a p h) k‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    ha.smooth.continuous.continuousOn
  refine ⟨B,(norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩),fun p h k => fc_bound k ?_⟩
  intro t ht
  rw [signal,norm_mul,norm_phase,mul_one]
  exact hB t ht

lemma Amplitude.ends (ha : Amplitude a) (p : ℝ → ℝ) (h : ℝ) :
    signal a p h 1 = signal a p h 0 := by
  simp [signal,ha.low.self_of_nhds,ha.high.self_of_nhds]

lemma Amplitude.one_step (ha : Amplitude a) (hp : ContDiff ℝ ∞ p)
    {h : ℝ} (hh : 0 < h) {k : ℤ} (hk : k ≠ 0) :
    ‖fc (signal a p h) k‖ ≤
      (‖fc (signal (deriv a) p h) k‖ + h⁻¹ * ‖fc (signal (shifted a p) p h) k‖) / width k := by
  let f := signal (deriv a) p h
  let g := fun t => (h:ℂ)⁻¹ * signal (shifted a p) p h t
  have hf : Continuous f := ha.derivative.continuous hp h
  have hg : Continuous g := continuous_const.mul ((ha.shift hp).continuous hp h)
  have hw := fc_step (g:=f+g) (ha.signal_deriv hp h) (hf.add hg) (ha.ends p h) hk
  rw [fc_add _ _ hf hg] at hw
  refine hw.trans (div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (width_pos _).le)
  simp only [g,f,fc,fourierCoeffOn.const_mul,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hh.le,le_refl]

theorem Amplitude.rapid (ha : Amplitude a) (hp : ContDiff ℝ ∞ p) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Set.Ioc (0:ℝ) 1, ∀ k,
      ‖fc (signal a p h) k‖ ≤ A / (h * width k)^m := by
  induction m generalizing a with
  | zero => simpa only [pow_zero,div_one] using
      (show ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Set.Ioc (0:ℝ) 1, ∀ k,
        ‖fc (signal a p h) k‖ ≤ A by
          obtain ⟨A,hA,h⟩ := ha.bounded
          exact ⟨A,hA,fun _ _ => h _ _⟩)
  | succ m ih =>
    obtain ⟨A,hA,h₁⟩ := ih ha.derivative
    obtain ⟨B,hB,h₂⟩ := ih (ha.shift hp)
    obtain ⟨C,hC,h₃⟩ := ha.bounded
    refine ⟨A+B+C,by positivity,fun h hh k => ?_⟩
    have h0 := hh.1
    have wk := width_pos k
    by_cases hk : k = 0
    · rw [hk,width,if_pos rfl,mul_one]
      refine (h₃ _ _ _).trans ((le_div_iff₀ (by positivity)).mpr ?_)
      exact (mul_le_of_le_one_right hC (pow_le_one₀ h0.le hh.2)).trans (by linarith)
    refine (ha.one_step hp h0 hk).trans ?_
    calc
      _ ≤ (A / (h*width k)^m + h⁻¹ * (B / (h*width k)^m)) / width k := by
        gcongr
        · exact h₁ _ hh _
        · exact h₂ _ hh _
      _ = (A*h+B) / (h*width k)^(m+1) := by rw [pow_succ];field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (by linarith [mul_le_of_le_one_right hA hh.2]) (by positivity)

lemma Amplitude.summable (ha : Amplitude a) (hp : ContDiff ℝ ∞ p)
    {h : ℝ} (hh : h ∈ Set.Ioc (0:ℝ) 1) :
    Summable (fc (signal a p h)) := by
  obtain ⟨A,_,hA⟩ := ha.rapid hp 2
  apply Summable.of_norm_bounded (summand_sum.mul_left (A/h^2))
  intro k
  refine (hA _ hh k).trans_eq ?_
  rw [summand,mul_pow]
  ring

lemma Amplitude.expand (ha : Amplitude a) (hp : ContDiff ℝ ∞ p)
    {h : ℝ} (hh : h ∈ Set.Ioc (0:ℝ) 1) {v : ℝ} (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    HasSum (fun k => fc (signal a p h) k * e k v) (signal a p h v) := by
  let F : C(AddCircle (1:ℝ),ℂ) :=
    ⟨AddCircle.liftIoc 1 0 (signal a p h),
      AddCircle.liftIoc_zero_continuous (ha.ends p h).symm
        (ha.continuous hp h).continuousOn⟩
  have hco : fourierCoeff ⇑F = fc (signal a p h) := by
    funext k
    simpa [F,fc] using (fourierCoeff_liftIoc_eq (T:=(1:ℝ)) (a:=0) (signal a p h) k)
  have hl : F (v : AddCircle (1:ℝ)) = signal a p h v :=
    AddCircle.liftIoc_coe_apply (p:=(1:ℝ)) (a:=0) (f:=signal a p h) (x:=v) (by simpa using hv)
  have hs := has_pointwise_sum_fourier_series_of_summable (f:=F)
    (hco.symm ▸ ha.summable hp hh) (v : AddCircle (1:ℝ))
  simpa only [hco,hl,fourier_e,smul_eq_mul] using hs

end Polygon.Hexagon.Packet
