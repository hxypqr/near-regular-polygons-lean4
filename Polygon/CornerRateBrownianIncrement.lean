import Polygon.CornerRateScalarBM

/-! Quantitative Gaussian estimates for the mesh construction. -/

noncomputable section
namespace Polygon.CornerRate.Construction
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace ApproxMotion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma tail_calc {s r v : ℝ} (hr : 0 < r) (hv : v ≤ 2*r) :
    -(s/(2*r))*s + v * (s/(2*r))^2/2 ≤ -(s^2/(4*r)) := by
  calc
    _ ≤ -(s/(2*r))*s + 2*r * (s/(2*r))^2/2 := by gcongr
    _ = _ := by field_simp; ring

lemma geometric_calc (n : ℕ) (hn : 4 ≤ n) :
    exp (-((((1:ℝ)/2)^n)^2/(4*((1:ℝ)/16)^n))) ≤ (((1:ℝ)/2)^10)^n := by
  have hg : (40:ℝ)*n ≤ 4^n := by
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ,Nat.cast_succ]
      have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have he : (((1:ℝ)/2)^n)^2 / (4*((1:ℝ)/16)^n) = 4^n/4 := by
    rw [← pow_mul,mul_comm n,pow_mul, mul_comm (4:ℝ) (((1:ℝ)/16)^n),
      ← div_div,← div_pow]
    norm_num
  rw [he]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀
    (exp_pos _).le Real.exp_neg_one_lt_half.le 10) n)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  linarith

lemma upper_increment (h : IsPreBrownianReal B μ) (n : ℕ) (hn : 4 ≤ n)
    (i j : T) (hd : dist i j ≤ 2*((1:ℝ)/16)^n) :
    μ.real {ω | ((1:ℝ)/2)^n ≤ B (clock i) ω - B (clock j) ω} ≤
      (((1:ℝ)/2)^10)^n := by
  haveI := h.isGaussianProcess.isProbabilityMeasure
  let s := ((1:ℝ)/2)^n
  let r := ((1:ℝ)/16)^n
  let X := B (clock i) - B (clock j)
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 < s/(2*r) := by unfold s; positivity
  have hg := (h.hasLaw_sub (clock i) (clock j)).map_eq
  have hi : Integrable (fun ω => exp (s/(2*r)*X ω)) μ := by
    rw [← mgf_pos_iff,mgf_gaussianReal hg]
    exact exp_pos _
  have hh := measure_ge_le_exp_mul_mgf s hp.le hi
  rw [mgf_gaussianReal hg,zero_mul,zero_add,← exp_add] at hh
  exact hh.trans ((exp_le_exp.mpr (tail_calc hr hd)).trans (geometric_calc n hn))

end ApproxMotion
end Polygon.CornerRate.Construction
