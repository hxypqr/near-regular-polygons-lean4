import Polygon.Basic
import Polygon.OrbitSectorSine

/-! # Computing a kernel trace by angular Parseval

The positive kernel is the Gram kernel of the family F(a,·).
Factorization makes no pointwise Fourier convergence assumption.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

structure Rows where
  F : ℝ → Plane → ℝ
  C : ℝ
  nonneg : 0 ≤ C
  meas : Measurable (Function.uncurry F)
  bound : ∀ a z, ‖F a z‖ ≤ C
  int : Integrable (Function.uncurry F) (unit.prod volume)

namespace Rows
variable (D : Rows) (n : ℕ)

def projection (n : ℕ) (z : Plane) := ∫ a, basisFun n a * D.F a z ∂unit

lemma section_meas (z : Plane) : Measurable (fun a => D.F a z) :=
  D.meas.comp (measurable_id.prodMk measurable_const)

lemma lp (z : Plane) : MemLp (fun a => D.F a z) 2 unit :=
  MemLp.of_bound (D.section_meas z).aestronglyMeasurable _
    (Eventually.of_forall fun a => D.bound a z)

lemma proj_bound (z : Plane) : ‖D.projection n z‖ ≤ sqrt 2 * D.C := by
  have hb (a : ℝ) : ‖basisFun n a * D.F a z‖ ≤ sqrt 2 * D.C := by
    rw [norm_mul]
    exact mul_le_mul (basis_bound n a) (D.bound a z) (norm_nonneg _) (sqrt_nonneg _)
  have he := norm_integral_le_of_norm_le (μ:=unit) (integrable_const (sqrt 2 * D.C))
    (Eventually.of_forall hb)
  simpa [unit,projection,Real.volume_real_Ioo] using he

lemma proj_meas : Measurable (D.projection n) := by
  have hm : Measurable (fun p : ℝ × Plane => basisFun n p.1 * D.F p.1 p.2) :=
    ((basis_cont n).measurable.comp measurable_fst).mul D.meas
  exact (hm.stronglyMeasurable.integral_prod_left' (μ:=unit)).measurable

lemma pair {H : Plane → ℝ} {B : ℝ} (hH : Measurable H) (hb : ∀ z, ‖H z‖ ≤ B) :
    Integrable (fun z => D.projection n z * H z) volume ∧
    (∫ z, D.projection n z * H z) =
      ∫ a, basisFun n a * (∫ z, D.F a z * H z) ∂unit := by
  let f := fun a z => basisFun n a * D.F a z * H z
  have hm : Measurable (Function.uncurry f) :=
    (((basis_cont n).measurable.comp measurable_fst).mul D.meas).mul (hH.comp measurable_snd)
  have hi : Integrable (Function.uncurry f) (unit.prod volume) := by
    apply ((D.int.norm.const_mul (sqrt 2)).mul_const B).mono' hm.aestronglyMeasurable
    filter_upwards with p
    simp only [Function.uncurry,f,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (basis_bound n p.1) (norm_nonneg _))
      (hb _) (by positivity) (by positivity)
  have he : (fun z => D.projection n z * H z) = (fun z => ∫ a, f a z ∂unit) := by
    funext z
    rw [projection,← integral_mul_const]
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp only [f,mul_assoc,integral_const_mul]

lemma proj_sq : Integrable (fun z => D.projection n z ^ 2) volume := by
  simpa only [sq] using (D.pair n (D.proj_meas n) (D.proj_bound n)).1

lemma norm_int : Integrable (fun p : ℝ × Plane => D.F p.1 p.2 * D.F p.1 p.2)
    (unit.prod volume) := by
  apply (D.int.norm.mul_const D.C).mono' (D.meas.mul D.meas).aestronglyMeasurable
  filter_upwards with p
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (D.bound _ _) (norm_nonneg _)

lemma square_sum :
    HasSum (fun n => ∫ z, D.projection n z ^ 2) (∫ a, ∫ z, D.F a z * D.F a z ∂volume ∂unit) := by
  let S := fun N z => ∑ n ∈ Finset.range N, D.projection n z ^ 2
  let g := fun z => ∫ a, D.F a z * D.F a z ∂unit
  have hs (z : Plane) : HasSum (fun n => D.projection n z ^ 2) (g z) := parseval (D.lp z)
  have h₁ (N) : Integrable (S N) volume := integrable_finsetSum _ (fun i _ => D.proj_sq i)
  have h₂ (N) : ∀ᵐ z ∂volume, ‖S N z‖ ≤ g z := by
    filter_upwards with z
    have hp : 0 ≤ S N z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hp]
    exact ((hs z).summable.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)).trans_eq
      (hs z).tsum_eq
  have h₃ : Tendsto (fun N => ∫ z, S N z) atTop (𝓝 (∫ z, g z)) :=
    tendsto_integral_of_dominated_convergence g (fun N => (h₁ N).aestronglyMeasurable)
      D.norm_int.integral_prod_right h₂ (Eventually.of_forall fun z => (hs z).tendsto_sum_nat)
  rw [← integral_prod _ D.norm_int, integral_prod_symm _ D.norm_int]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _).mpr
  apply h₃.congr'
  exact Eventually.of_forall fun N => integral_finsetSum _ (fun i _ => D.proj_sq i)

def moment (K : ℝ → ℝ → ℝ) (n : ℕ) :=
  ∫ a, basisFun n a * (∫ b, basisFun n b * K a b ∂unit) ∂unit

theorem trace {K : ℝ → ℝ → ℝ} (hK : ∀ a b, (∫ z, D.F a z * D.F b z) = K a b) :
    HasSum (moment K) (∫ a, K a a ∂unit) := by
  simp_rw [← hK]
  apply D.square_sum.congr_fun
  intro n
  unfold moment
  simp only [sq]
  rw [(D.pair n (D.proj_meas n) (D.proj_bound n)).2]
  apply integral_congr_ae
  filter_upwards with a
  congr 1
  have hm : Measurable (D.F a) := D.meas.comp (measurable_const.prodMk measurable_id)
  rw [show (∫ z, D.F a z * D.projection n z) = ∫ z, D.projection n z * D.F a z by
    simp only [mul_comm]]
  rw [(D.pair n hm (D.bound a)).2]
  simp only [← hK,mul_comm]

end Rows
end CornerRate.Sector
end Polygon
