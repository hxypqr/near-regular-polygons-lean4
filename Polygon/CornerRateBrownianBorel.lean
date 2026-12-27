import Polygon.CornerRateBrownianIncrement
import Polygon.CornerRateBrownianNet

/-! Uniform, almost sure oscillation bounds on adjacent finite nets.
A fixed extra point may be included to identify the modification. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace ApproxMotion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def test (t : T) (n : ℕ) := insert t ((grid n).nodes ∪ (grid (n+1)).nodes)

lemma count (t : T) (n : ℕ) : (test t n).card ≤ 35 * 16^n := by
  have h := grid_count n
  have k := grid_count (n+1)
  rw [pow_succ] at k
  have hi := Finset.card_union_le (grid n).nodes (grid (n+1)).nodes
  unfold test
  have hpos : 0 < (16:ℕ)^n := by positivity
  exact (Finset.card_insert_le _ _).trans (by omega)

def exception (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (p : T × T) :=
  {ω | dist p.1 p.2 ≤ 2*radius n ∧ level n ≤ B (clock p.1) ω - B (clock p.2) ω}

def badSet (B : ℝ≥0 → Ω → ℝ) (t : T) (n : ℕ) :=
  ⋃ p ∈ (test t n) ×ˢ (test t n), exception B n p

lemma probability (h : IsPreBrownianReal B μ) (t : T) {n : ℕ} (hn : 4 ≤ n) :
    μ.real (badSet B t n) ≤ 35^2 * ((1:ℝ)/4)^n := by
  haveI := h.isGaussianProcess.isProbabilityMeasure
  have hp (p : T × T) : μ.real (exception B n p) ≤ (((1:ℝ)/2)^10)^n := by
    by_cases hd : dist p.1 p.2 ≤ 2*radius n
    · exact (measureReal_mono (fun _ hw => hw.2) (measure_ne_top _ _)).trans
        (upper_increment h n hn p.1 p.2 hd)
    rw [show exception B n p = ∅ by ext; simp [exception,hd],measureReal_empty]
    positivity
  refine (measureReal_biUnion_finset_le (μ := μ) _ _).trans
    ((Finset.sum_le_sum (fun p _ => hp p)).trans ?_)
  rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul, Nat.cast_mul]
  have hc : ((test t n).card : ℝ) ≤ 35*16^n := by exact_mod_cast count t n
  calc
    _ ≤ (35*16^n) * (35*16^n) * (((1:ℝ)/2)^10)^n := by gcongr
    _ = _ := by
      rw [show (35*16^n) * (35*16^n) = (35:ℝ)^2 * (16^n * 16^n) by ring,
        mul_assoc,← mul_pow,← mul_pow]
      norm_num

theorem eventual_control (h : IsPreBrownianReal B μ) (t : T) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ i ∈ test t n, ∀ j ∈ test t n,
      dist i j ≤ 2*radius n → dist (B (clock i) ω) (B (clock j) ω) ≤ level n := by
  haveI := h.isGaussianProcess.isProbabilityMeasure
  have hs : Summable (fun n => μ.real (badSet B t n)) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
        (35^2)) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact probability h t hn
  have he : ∑' n, μ (badSet B t n) ≠ ⊤ := by
    have hh := hs.tsum_ofReal_lt_top
    simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    exact hh.ne
  filter_upwards [ae_eventually_notMem he] with ω hω
  filter_upwards [hω] with n hn
  have hw (i j : T) (hi : i ∈ test t n) (hj : j ∈ test t n)
      (hd : dist i j ≤ 2*radius n) :
      B (clock i) ω - B (clock j) ω ≤ level n := by
    by_contra! hh
    exact hn (mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,hd,hh.le⟩)
  intro i hi j hj hd
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hw j i hj hi (by rwa [dist_comm])],hw i j hi hj hd⟩

end ApproxMotion
end Polygon.CornerRate.Construction
