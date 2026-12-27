import Polygon.CornerRateTail
import Polygon.Erosion

/-! Uniform exponential remainders for heat traces from the bridge
erosion formula. No moment bound on the exceptional event is needed. -/

noncomputable section
namespace Polygon.CornerRate
open MeasureTheory Set Filter Topology Real ShapeRate Erosion

variable {Ω : Type} [MeasurableSpace Ω] {a C : ℝ} {P : ℝ → Body} {L : Law Ω}

lemma sample_bounds (L : Law Ω) (K : Body) (s : ℝ) (ω : Ω) :
    0 ≤ sample K s L.path ω ∧ sample K s L.path ω ≤ area K := by
  refine ⟨measureReal_nonneg,measureReal_mono ?_ K.compact.measure_ne_top⟩
  intro x hx
  have h := hx 0 (subset_convexHull ℝ _ (L.origin ω))
  simpa using h

lemma sample_integrable (L : Law Ω) (K : Body) {s : ℝ} (hs : 0 < s) :
    Integrable (sample K s L.path) L.μ := by
  haveI := L.prob
  have hm : Measurable (sample K s L.path) := by
    have h := measurable_measure_prodMk_left (ν:=volume)
      ((L.measurable K s hs).preimage measurable_swap)
    have he : sample K s L.path = fun ω =>
        (volume (Prod.mk ω ⁻¹' (Prod.swap ⁻¹' event K s L.path))).toReal := by
      funext ω
      rw [sample,← survival]
      rfl
    rw [he]
    exact h.ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable (area K) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sample_bounds L K s ω).1]
  exact (sample_bounds L K s ω).2

/-- The geometric data on a real polygon arc. The two random terms
are the side-length weighted sum of support numbers and the area of
the outer polygon. Their deterministic bounds are given on centered
balls, whereas the exactness criterion allows translated balls. -/
structure Model (L : Law Ω) (P : ℝ → Body) (a C : ℝ) where
  length : ℝ → Ω → ℝ
  outer : ℝ → Ω → ℝ
  nonneg : 0 ≤ C
  area_le : ∀ s ∈ Icc (0:ℝ) 1, area (P s) ≤ C
  length_int : ∀ s ∈ Icc (0:ℝ) 1, Integrable (length s) L.μ
  outer_int : ∀ s ∈ Icc (0:ℝ) 1, Integrable (outer s) L.μ
  mean : ∀ s ∈ Icc (0:ℝ) 1, (∫ ω, length s ω ∂L.μ) = sqrt (π/8)*perimeter (P s)
  bounds : ∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ ω ∂L.μ, ∀ R : ℝ, 0 ≤ R →
    L.path ω ⊆ Metric.closedBall 0 R →
      ‖length s ω‖ ≤ C * R ∧ ‖outer s ω‖ ≤ C * R^2
  quadratic : ∀ s ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂L.μ, Fits a t (L.path ω) →
    sample (P s) (sqrt (2*t)) L.path ω =
      area (P s) - sqrt (2*t) * length s ω + (2*t)*outer s ω

namespace Model

variable (M : Model L P a C)

def discrepancy (t s : ℝ) (ω : Ω) :=
  sample (P s) (sqrt (2*t)) L.path ω - area (P s) +
    sqrt (2*t)*M.length s ω - (2*t)*M.outer s ω

def constant (s : ℝ) := (∫ ω, M.outer s ω ∂L.μ) / (2*π)

def residual (t s : ℝ) :=
  heat (P s) t - area (P s)/(4*π*t) + perimeter (P s)/(8*sqrt (π*t)) - M.constant s

variable {s t : ℝ}

lemma integrable (hs : s ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    Integrable (M.discrepancy t s) L.μ := by
  haveI := L.prob
  exact (((sample_integrable L (P s) (by positivity : 0 < sqrt (2*t))).sub
    (integrable_const _)).add ((M.length_int s hs).const_mul _)).sub
      ((M.outer_int s hs).const_mul _)

private lemma sqrt_coeff (ht : 0 < t) :
    sqrt (2*t)*sqrt (π/8) = sqrt (π*t)/2 := by
  rw [← sqrt_mul (by positivity),show 2*t*(π/8) = π*t/4 by ring,
    sqrt_div (by positivity)]
  norm_num

lemma integral (hs : s ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    (∫ ω, M.discrepancy t s ω ∂L.μ) = 4*π*t * M.residual t s := by
  haveI := L.prob
  have h₁ := sample_integrable L (P s) (by positivity : 0 < sqrt (2*t))
  have h₂ : Integrable (fun _ : Ω => area (P s)) L.μ := integrable_const _
  have h₃ := (M.length_int s hs).const_mul (sqrt (2*t))
  have h₄ := (M.outer_int s hs).const_mul (2*t)
  have h₅ : Integrable (fun ω => sample (P s) (sqrt (2*t)) L.path ω - area (P s)) L.μ := h₁.sub h₂
  have h₆ : Integrable (fun ω => sample (P s) (sqrt (2*t)) L.path ω - area (P s) +
      sqrt (2*t)*M.length s ω) L.μ := h₅.add h₃
  unfold discrepancy
  rw [integral_sub h₆ h₄,integral_add h₅ h₃,
    integral_sub h₁ h₂,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_const_mul,← L.formula (P s) (by positivity),M.mean s hs,
    ← mul_assoc (sqrt (2*t)),sqrt_coeff ht,scaled,sq_sqrt (by positivity),
    show 2*t/2 = t by ring,U,residual,constant]
  field_simp
  have h := congrArg (fun z : ℝ => z * perimeter (P s))
    (sq_sqrt (by positivity : 0 ≤ π*t))
  linarith only [h]

lemma estimate (hs : s ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ∀ᵐ ω ∂L.μ, (Fits a t (L.path ω) → M.discrepancy t s ω = 0) ∧
      ∀ c r, 0 ≤ r → L.path ω ⊆ Metric.closedBall c r →
        ‖M.discrepancy t s ω‖ ≤ (2*C)*(1+(2*sqrt (2*t)*r)^2) := by
  filter_upwards [M.quadratic s hs t ht,M.bounds s hs] with ω he hb
  constructor
  · intro h
    rw [discrepancy,he h]
    ring
  intro c r hr hsub
  have h₀ : dist c 0 ≤ r := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hsub (L.origin ω))
  have hsub' : L.path ω ⊆ Metric.closedBall 0 (2*r) :=
    hsub.trans (Metric.closedBall_subset_closedBall' (by linarith))
  obtain ⟨hl,ho⟩ := hb _ (by positivity) hsub'
  obtain ⟨hp,ha⟩ := sample_bounds L (P s) (sqrt (2*t)) ω
  have hK : ‖sample (P s) (sqrt (2*t)) L.path ω - area (P s)‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith only [M.area_le s hs,hp]
  have hL : ‖sqrt (2*t)*M.length s ω‖ ≤ sqrt (2*t)*(C*(2*r)) := by
    rw [norm_mul,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hO : ‖(2*t)*M.outer s ω‖ ≤ (2*t)*(C*(2*r)^2) := by
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)]
    exact mul_le_mul_of_nonneg_left ho (by positivity)
  unfold discrepancy
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hK hL)) hO
    |>.trans ?_)
  have hq : 2*t*(C*(2*r)^2) = C*(2*sqrt (2*t)*r)^2 := by
    rw [mul_pow (2*sqrt (2*t)),mul_pow (2:ℝ) (sqrt _),sq_sqrt (by positivity)]
    ring
  rw [hq]
  linarith only [mul_nonneg M.nonneg (sq_nonneg (2*sqrt (2*t)*r-1)),M.nonneg,
    mul_nonneg M.nonneg (sq_nonneg (2*sqrt (2*t)*r))]

private lemma absorb {d b : ℝ} (h : d < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), damp b t ≤ t * damp d t := by
  filter_upwards [self_mem_nhdsWithin,
    (damp_limit (sub_pos.mpr h) 1).eventually (gt_mem_nhds zero_lt_one)]
    with t (ht : 0 < t) hsmall
  rw [← div_le_iff₀ (damp_pos _ _),div_damp]
  rw [pow_one,← div_eq_mul_inv,div_lt_one ht] at hsmall
  exact hsmall.le

/-- The uniform real-axis error required by ShapeRate.Arc. It holds at
every rate below the squared common geometric cutoff. -/
theorem error (ha : 0 < a) (hprob : DiskUpper L.μ L.path a)
    (hb : ∀ᵐ ω ∂L.μ, Bornology.IsBounded (L.path ω))
    {d : ℝ} (hd : 0 < d) (hda : d < a^2) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ‖M.residual t s‖ ≤ A*damp d t := by
  haveI := L.prob
  obtain ⟨b,hdb,hba⟩ := exists_between hda
  let A := 4*(2*C*(1+a^2))
  have hC := M.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A / (4*π),?_⟩
  filter_upwards [self_mem_nhdsWithin,hprob.weighted hb ha (hd.trans hdb) hba,absorb hdb]
    with t (ht : 0 < t) hbound hsmall
  intro s hs
  have h := hbound _ _ (by positivity : 0 ≤ 2*C) (M.integrable hs ht) (M.estimate hs ht)
  rw [M.integral hs ht,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 4*π*t)] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*π*t)).mp
  calc
    _ ≤ A * damp b t := h
    _ ≤ A * (t*damp d t) := mul_le_mul_of_nonneg_left hsmall hA
    _ = _ := by field_simp

theorem arc (ha : 0 < a) (hprob : DiskUpper L.μ L.path a)
    (hb : ∀ᵐ ω ∂L.μ, Bornology.IsBounded (L.path ω))
    {d : ℝ} (hd : 0 < d) (hda : d < a^2)
    (derivatives : ∀ m : ℕ, ∃ (p : ℕ) (B : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContDiffOn ℝ ((m:WithTop ℕ∞)+1) (M.residual t) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (m+1) (M.residual t) (Icc 0 1) s‖ ≤ B*(t⁻¹)^p) :
    Arc M.residual d := ⟨M.error ha hprob hb hd hda,derivatives⟩

end Model
end Polygon.CornerRate
