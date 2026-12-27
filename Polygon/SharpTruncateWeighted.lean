import Polygon.SharpTruncateGrowth
import Polygon.SpectralGrowth

/-! # Simultaneous control of inverse spectral shifts
Only quadratic growth and an arbitrarily small exponential weight
are lost when summing all preceding indices in the Ky Fan inequality. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace


variable {P : Body} {c : Plane} {ν : ℝ} (D : Basis P P P)

private lemma majorant {B t C m x y h : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hm : 0 < m) (h₁ : m ≤ y) (h₂ : y ≤ x)
    (hh : 0 < h) (hl : h < 1) (ν : ℝ) :
    4*π*(y*h^2 + C^2) * (B*exp (t*y)*h^ν)^2 / y^2 ≤
      (4*π*(1+C^2)*B^2/m^2) * (1+x) * exp (2*t*x) * h^(2*ν) := by
  have hy := hm.trans_le h₁
  have hx := hy.trans_le h₂
  have hu : y*h^2 + C^2 ≤ (1+C^2)*(1+x) := by
    have hv := (mul_le_of_le_one_right hy.le (pow_le_one₀ hh.le hl.le (n:=2))).trans h₂
    linarith [mul_nonneg (sq_nonneg C) hx.le]
  have hv := exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₂ ht.le)
  have he : (B*exp (t*y)*h^ν)^2 ≤ (B*exp (t*x)*h^ν)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv hB.le) (by positivity)) _
  refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 4*π)) he (by positivity) (by positivity))
    (sq_nonneg _)).trans ((div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hm.le h₁ 2)).trans_eq ?_)
  rw [show 2*t*x = t*x + t*x by ring,exp_add,two_mul ν,Real.rpow_add hh]
  ring

theorem uniform_inverse (hd : UniformDecay D c ν) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K c h → ∀ n,
      (eigen P n)⁻¹ - (eigen K n)⁻¹ ≤
        A * (1+eigen P n)^2 * exp (2*t*eigen P n) * h^(2*ν) := by
  obtain ⟨C,_,hC⟩ := tests
  obtain ⟨B,hB,hb⟩ := hd t ht
  have hs := spectralSlope_pos P
  have hm := eigen_pos P 0
  let A := 4*π*(1+C^2)*B^2/(eigen P 0)^2
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A/spectralSlope P,by positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h hu hh hl K hK n
  change 0 < h at hh
  change h < 1 at hl
  obtain ⟨f,hf⟩ := hC c h hh
  have hx := eigen_pos P n
  let F := A * (1+eigen P n) * exp (2*t*eigen P n) * h^(2*ν)
  have hF : 0 ≤ F := by unfold F; positivity
  refine (shift D hK.1 n).trans (le_trans (b:=∑ _ ∈ Finset.range (n+1), F) ?_ ?_)
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' := eigen_ordered P (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact (div_le_div_of_nonneg_right (estimate D hK hf hh j (hu j)) (sq_nonneg _)).trans
      (majorant (C:=C) hB ht hm (eigen_ordered _ (Nat.zero_le _)) hj' hh hl ν)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hc : (n:ℝ)+1 ≤ (1+eigen P n)/spectralSlope P := by
    rw [le_div_iff₀ hs,mul_comm]
    exact (eigen_linear _ _).trans (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul_of_nonneg_right hc hF).trans_eq ?_
  unfold F
  ring

end Polygon.Sharp.Truncate
