import Polygon.OrbitHexWaveSommerfeldTime

/-! Uniqueness of arbitrary weighted L¹ profiles, without temporal
continuity. Testing by powers of exp(-t²) recovers every compact
smooth test on the positive time axis. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory
open scoped Polynomial ContDiff

def node (t : ℝ) := exp (-t^2)

lemma node_cont : Continuous node := by unfold node;fun_prop

lemma node_mem (t : ℝ) : node t ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩

variable {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi (0:ℝ)))
  (hm : ∀ k : ℕ, (∫ x in Ioi (0:ℝ), node x ^ k * f x) = 0)

include hi in
lemma node_int {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => g (node x) * f x) (Ioi (0:ℝ)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hg.continuousOn
  refine (hi.norm.const_mul C).mono'
    ((hg.comp node_cont).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ (node_mem x)) (norm_nonneg _)

include hi hm in
lemma polynomial (p : ℝ[X]) : (∫ x in Ioi (0:ℝ), p.eval (node x) * f x) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add,add_mul]
    rw [integral_add (node_int hi p.continuous) (node_int hi q.continuous),hp,hq,add_zero]
  | monomial k a =>
    simp_rw [Polynomial.eval_monomial,mul_assoc a]
    rw [integral_const_mul,hm,mul_zero]

include hi hm in
lemma continuous_test {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in Ioi (0:ℝ), g (node x) * f x) = 0 := by
  let N := ∫ x in Ioi (0:ℝ), ‖f x‖
  let A := ∫ x in Ioi (0:ℝ), g (node x) * f x
  have hn : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  change A = 0
  by_contra ha
  let ε := ‖A‖ / (N+1)
  have he : 0 < ε := div_pos (norm_pos_iff.mpr ha) (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hg.continuousOn ε he
  have he' : ‖A‖ ≤ ε * N := by
    rw [← sub_zero A,← polynomial hi hm p]
    unfold A N
    rw [← integral_sub (node_int hi hg) (node_int hi p.continuous),← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.norm.const_mul ε)
    filter_upwards with x
    have hh := hp _ (node_mem x)
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hlt := mul_lt_mul_of_pos_left (lt_add_one N) he
  rw [show ε * (N+1) = ‖A‖ from div_mul_cancel₀ _ (by positivity)] at hlt
  exact hlt.not_ge he'

lemma test_factor {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ t : ℝ, 0 < t → G (node t) = g t := by
  let G := fun y : ℝ => if y = 0 then 0 else g (√(-log y))
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,fun t ht => ?_⟩
  · intro y
    by_cases hy : y = 0
    · subst y
      obtain ⟨B,hB⟩ := (show IsCompact (tsupport g) from hs).bddAbove
      have he : Tendsto (fun x : ℝ => √(-log x)) (𝓝[≠] 0) atTop :=
        tendsto_sqrt_atTop.comp (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsNE_zero)
      have hf := eventually_nhdsWithin_iff.mp (he.eventually (eventually_gt_atTop B))
      refine (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hf] with x hx
      by_cases hx' : x = 0
      · simp [G,hx']
      have hz := image_eq_zero_of_notMem_tsupport
        (show √(-log x) ∉ tsupport g from fun h => (hx hx').not_ge (hB h))
      simp [G,hx',hz]
    have hg : ContinuousAt (fun x => g (√(-log x))) y :=
      hc.continuousAt.comp (continuousAt_log hy).neg.sqrt
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hy] with x hx
    simp [G,hx]
  · simp [G,node,(exp_pos _).ne',sqrt_sq ht.le]

include hi hm in
theorem moments_zero : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), f x = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable ?_
  intro g hg hs
  obtain ⟨G,hG,he⟩ := test_factor hg.continuous hs
  refine Eq.trans ?_ (continuous_test hi hm hG)
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
    simp only [smul_eq_mul,he t ht])

end Polygon.CornerRate.Angle.Sommerfeld
