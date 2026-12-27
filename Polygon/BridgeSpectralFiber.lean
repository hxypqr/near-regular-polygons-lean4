import Polygon.BridgePointKernel

/-! # Recovering the diagonal projector of a single eigenspace

The Gaussian heat sums are sampled at integer translates of one time.
A polynomial in the sampled variable converges pointwise to the indicator
of the target frequency, including when that frequency is multiple. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Filter Real Topology Set MeasureTheory

private def peak (μ e : ℝ) := 1 - (exp (-e) - exp (-μ))^2

private lemma moments {e a : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 < t → HasSum (fun j => exp (-t * e j) * a j) 0)
    (μ : ℝ) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    HasSum (fun j => exp (-t * e j) * a j * peak μ (e j)^k) 0 := by
  induction k generalizing t with
  | zero => simpa using h t ht
  | succ k ih =>
    have H := ((ih t ht).sub (ih (t+2) (by positivity))).add
      (((ih (t+1) (by positivity)).mul_left (2*exp (-μ))).sub
        ((ih t ht).mul_left (exp (-μ)^2)))
    simp only [sub_zero,mul_zero,add_zero] at H
    refine H.congr_fun fun j => ?_
    dsimp only [peak]
    rw [show -(t+2)*e j = -t*e j+(-e j + -e j) by ring,
      show -(t+1)*e j = -t*e j+ -e j by ring, exp_add,exp_add,exp_add]
    ring

theorem spectral_fiber {e a : ℕ → ℝ} (he : ∀ j, 0 ≤ e j)
    (h : ∀ t : ℝ, 0 < t → HasSum (fun j => exp (-t * e j) * a j) 0)
    {μ : ℝ} (hl : 0 ≤ μ) {I : Finset ℕ} (hI : ∀ j, j ∈ I ↔ e j = μ) :
    ∑ j ∈ I, a j = 0 := by
  classical
  let b (j : ℕ) := exp (-(1:ℝ)*e j) * a j
  let f (k j : ℕ) := b j * peak μ (e j)^k
  let g (j : ℕ) := if j ∈ I then b j else 0
  have hb : Summable (fun j => ‖b j‖) := (h 1 one_pos).summable.norm
  have hp (j : ℕ) : peak μ (e j) ∈ Icc (0:ℝ) 1 := by
    have hu := exp_le_one_iff.mpr (neg_nonpos.mpr (he j))
    have hv := exp_le_one_iff.mpr (neg_nonpos.mpr hl)
    have hsq : (exp (-e j) - exp (-μ))^2 ≤ 1^2 := by
      apply sq_le_sq'
      · linarith [exp_pos (-e j)]
      · linarith [exp_pos (-μ)]
    unfold peak
    constructor <;> nlinarith [sq_nonneg (exp (-e j) - exp (-μ))]
  have hlim : Tendsto (fun k => ∑' j, f k j) atTop (𝓝 (∑' j, g j)) := by
    refine tendsto_tsum_of_dominated_convergence hb ?_ (Eventually.of_forall fun k j => ?_)
    · intro j
      by_cases hj : j ∈ I
      · simp [g,f,hj,peak,(hI j).mp hj]
      have hx : exp (-e j) - exp (-μ) ≠ 0 := by
        simp only [ne_eq,sub_eq_zero,exp_eq_exp,neg_inj]
        exact mt (hI j).mpr hj
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (hp j).1
        (show peak μ (e j) < 1 from sub_lt_self _ (sq_pos_of_ne_zero hx))
      simpa [g,hj,f] using ht.const_mul (b j)
    · unfold f
      rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (hp j).1 _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hp j).1 (hp j).2)
  have hz : (∑' j, g j) = 0 :=
    tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0:ℝ))).congr
      (fun k => (moments h μ k 1 one_pos).tsum_eq.symm))
  rw [tsum_eq_sum (s := I) (fun j hj => by simp [g,hj])] at hz
  apply (mul_eq_zero.mp (show exp (-μ) * (∑ j ∈ I, a j) = 0 from ?_)).resolve_left
    (exp_pos _).ne'
  rw [Finset.mul_sum,← hz]
  exact Finset.sum_congr rfl fun j hj => by simp [g,hj,b,(hI j).mp hj]

theorem pointMode_fiber {K : Body} {x y : Plane}
    (h : ∀ t : ℝ, 0 < t → Construction.standard.real (survives K t x x) =
      Construction.standard.real (survives K t y y))
    (Λ : Set.range (eigen K)) (I : Finset ℕ) (hI : ∀ j, j ∈ I ↔ eigen K j = Λ.val) :
    ∑ j ∈ I, (pointMode K j x)^2 = ∑ j ∈ I, (pointMode K j y)^2 := by
  obtain ⟨i,hi⟩ := Λ.property
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  apply spectral_fiber (eigen_nonneg K) _ (hi ▸ eigen_nonneg K i) hI
  intro t ht
  have hm := (pointwise_diagonal K x ht).sub (pointwise_diagonal K y ht)
  simpa only [h t ht,sub_self,mul_sub] using hm

end Polygon.CornerRate.Kernel
